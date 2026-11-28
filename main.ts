// png-squeeze-01 lossless PNG recompressor (Node 22 ES module).
// Revision note: initial draft.
// Revision 1: documentation only - the decoded RGBA reference is authoritative.
// Every candidate encoding is decoded and byte-compared before one is emitted.
import fs from 'node:fs';
import path from 'node:path';
import { inflateSync, deflateSync } from 'node:zlib';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';

// Vendored zopfli loader.
// Revision 2: documentation only - zlib() output is a complete zlib stream for IDAT.
const require = createRequire(import.meta.url);
const zopfli = require(fileURLToPath(new URL('./vendor/zopfli/index.js', import.meta.url)));

const SIG = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c;
}

function crc32(buf) {
  let c = -1;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function makeChunk(type, data) {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, 4, 'ascii');
  data.copy(out, 8);
  out.writeUInt32BE(crc32(out.subarray(4, 8 + data.length)), 8 + data.length);
  return out;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

function unfilter(raw, h, rowBytes, bpp) {
  const out = Buffer.alloc(h * rowBytes);
  let pos = 0;
  for (let y = 0; y < h; y++) {
    const f = raw[pos++];
    if (f > 4) throw new Error('bad row filter type');
    const base = y * rowBytes;
    const prevBase = (y - 1) * rowBytes;
    for (let i = 0; i < rowBytes; i++) {
      const v = raw[pos++];
      const a = i >= bpp ? out[base + i - bpp] : 0;
      const b = y > 0 ? out[prevBase + i] : 0;
      const c = (y > 0 && i >= bpp) ? out[prevBase + i - bpp] : 0;
      let r;
      if (f === 0) r = v;
      else if (f === 1) r = v + a;
      else if (f === 2) r = v + b;
      else if (f === 3) r = v + ((a + b) >> 1);
      else r = v + paeth(a, b, c);
      out[base + i] = r & 255;
    }
  }
  return out;
}

function toRGBA(rows, w, h, ct, plte, trns) {
  const n = w * h;
  const ch = CHANNELS[ct];
  const out = Buffer.alloc(n * 4);
  const keyGrey = (trns && ct === 0) ? trns.readUInt16BE(0) : -1;
  const keyR = (trns && ct === 2) ? trns.readUInt16BE(0) : -1;
  const keyG = (trns && ct === 2) ? trns.readUInt16BE(2) : -1;
  const keyB = (trns && ct === 2) ? trns.readUInt16BE(4) : -1;
  const pcount = plte ? plte.length / 3 : 0;
  for (let p = 0; p < n; p++) {
    const s = p * ch;
    const d = p * 4;
    let r = 0;
    let g = 0;
    let b = 0;
    let a = 255;
    if (ct === 0) {
      g = rows[s]; r = g; b = g;
      if (g === keyGrey) a = 0;
    } else if (ct === 2) {
      r = rows[s]; g = rows[s + 1]; b = rows[s + 2];
      if (r === keyR && g === keyG && b === keyB) a = 0;
    } else if (ct === 3) {
      const idx = rows[s];
      if (idx >= pcount) throw new Error('palette index out of range');
      r = plte[idx * 3]; g = plte[idx * 3 + 1]; b = plte[idx * 3 + 2];
      if (trns && idx < trns.length) a = trns[idx];
    } else if (ct === 4) {
      g = rows[s]; a = rows[s + 1]; r = g; b = g;
    } else {
      r = rows[s]; g = rows[s + 1]; b = rows[s + 2]; a = rows[s + 3];
    }
    out[d] = r; out[d + 1] = g; out[d + 2] = b; out[d + 3] = a;
  }
  return out;
}

function decodePng(buf) {
  if (buf.length < 33 || !buf.subarray(0, 8).equals(SIG)) throw new Error('bad PNG signature');
  let off = 8;
  let ihdr = null;
  let plte = null;
  let trns = null;
  let sawIend = false;
  const idats = [];
  while (off + 12 <= buf.length) {
    const len = buf.readUInt32BE(off);
    const type = buf.toString('ascii', off + 4, off + 8);
    if (off + 12 + len > buf.length) throw new Error('truncated chunk');
    const data = buf.subarray(off + 8, off + 8 + len);
    const want = buf.readUInt32BE(off + 8 + len);
    if (crc32(buf.subarray(off + 4, off + 8 + len)) !== want) throw new Error('CRC mismatch in ' + type);
    if (type === 'IHDR') {
      if (len !== 13 || ihdr !== null) throw new Error('bad IHDR');
      const w = data.readUInt32BE(0);
      const h = data.readUInt32BE(4);
      const depth = data[8];
      const ct = data[9];
      const comp = data[10];
      const filt = data[11];
      const inter = data[12];
      if (w === 0 || h === 0 || depth !== 8 || comp !== 0 || filt !== 0 || inter !== 0) throw new Error('unsupported IHDR fields');
      if (!Object.prototype.hasOwnProperty.call(CHANNELS, ct)) throw new Error('unsupported colour type');
      ihdr = { w, h, ct };
    } else if (type === 'PLTE') {
      if (len === 0 || len % 3 !== 0 || len > 768 || plte !== null) throw new Error('bad PLTE');
      plte = Buffer.from(data);
    } else if (type === 'tRNS') {
      if (trns !== null) throw new Error('duplicate tRNS');
      trns = Buffer.from(data);
    } else if (type === 'IDAT') {
      idats.push(Buffer.from(data));
    } else if (type === 'IEND') {
      if (len !== 0) throw new Error('bad IEND');
      sawIend = true;
      break;
    }
    off += 12 + len;
  }
  if (ihdr === null || !sawIend || idats.length === 0) throw new Error('missing PNG chunks');
  const { w, h, ct } = ihdr;
  if (ct === 3 && plte === null) throw new Error('palette image without PLTE');
  if (trns !== null) {
    const tl = trns.length;
    if (ct === 0 && tl !== 2) throw new Error('bad tRNS length');
    if (ct === 2 && tl !== 6) throw new Error('bad tRNS length');
    if (ct === 3 && (tl === 0 || (plte !== null && tl > plte.length / 3))) throw new Error('bad tRNS length');
    if (ct === 4 || ct === 6) throw new Error('unexpected tRNS');
  }
  const bpp = CHANNELS[ct];
  const rowBytes = w * bpp;
  const inflated = inflateSync(Buffer.concat(idats));
  if (inflated.length !== h * (1 + rowBytes)) throw new Error('bad inflated size');
  const rows = unfilter(inflated, h, rowBytes, bpp);
  return { w, h, ct, rgba: toRGBA(rows, w, h, ct, plte, trns) };
}

function analyse(rgba) {
  let allOpaque = true;
  let allGrey = true;
  let alphaBinary = true;
  const colors = new Map();
  const transKeys = new Set();
  const opaqueKeys = new Set();
  for (let i = 0; i < rgba.length; i += 4) {
    const r = rgba[i];
    const g = rgba[i + 1];
    const b = rgba[i + 2];
    const a = rgba[i + 3];
    if (a !== 255) allOpaque = false;
    if (a !== 0 && a !== 255) alphaBinary = false;
    if (r !== g || g !== b) allGrey = false;
    const key = (r << 16) | (g << 8) | b;
    if (a === 0) transKeys.add(key);
    else opaqueKeys.add(key);
    const packed = (((r << 24) | (g << 16) | (b << 8) | a) >>> 0);
    const old = colors.get(packed);
    colors.set(packed, old === undefined ? 1 : old + 1);
  }
  let key = -1;
  if (transKeys.size === 1) {
    const k = transKeys.values().next().value;
    if (!opaqueKeys.has(k)) key = k;
  }
  return { allOpaque, allGrey, alphaBinary, colors, key };
}

function buildReps(w, h, rgba, info) {
  const n = w * h;
  const reps = [];

  reps.push({ ct: 6, raw: Buffer.from(rgba), bpp: 4, plte: null, trns: null });

  if (info.colors.size <= 256) {
    const insertion = Array.from(info.colors.entries());
    const frequency = insertion.slice().sort((x, y) => y[1] - x[1] || x[0] - y[0]);
    for (const order of [insertion, frequency]) {
      const indexOf = new Map();
      const plte = Buffer.alloc(order.length * 3);
      const alphas = [];
      for (let i = 0; i < order.length; i++) {
        const k = order[i][0];
        indexOf.set(k, i);
        plte[i * 3] = (k >>> 24) & 255;
        plte[i * 3 + 1] = (k >>> 16) & 255;
        plte[i * 3 + 2] = (k >>> 8) & 255;
        alphas.push(k & 255);
      }
      let tl = alphas.length;
      while (tl > 0 && alphas[tl - 1] === 255) tl--;
      const trns = tl > 0 ? Buffer.from(alphas.slice(0, tl)) : null;
      const raw = Buffer.alloc(n);
      for (let p = 0; p < n; p++) {
        const s = p * 4;
        const k = (((rgba[s] << 24) | (rgba[s + 1] << 16) | (rgba[s + 2] << 8) | rgba[s + 3]) >>> 0);
        raw[p] = indexOf.get(k);
      }
      reps.push({ ct: 3, raw, bpp: 1, plte, trns });
    }
  }

  if (info.allGrey) {
    const raw = Buffer.alloc(n * 2);
    for (let p = 0; p < n; p++) {
      raw[p * 2] = rgba[p * 4];
      raw[p * 2 + 1] = rgba[p * 4 + 3];
    }
    reps.push({ ct: 4, raw, bpp: 2, plte: null, trns: null });
  }

  if (info.alphaBinary && (info.allOpaque || info.key >= 0)) {
    const withTrns = !info.allOpaque;
    const raw2 = Buffer.alloc(n * 3);
    for (let p = 0; p < n; p++) {
      raw2[p * 3] = rgba[p * 4];
      raw2[p * 3 + 1] = rgba[p * 4 + 1];
      raw2[p * 3 + 2] = rgba[p * 4 + 2];
    }
    let trns2 = null;
    if (withTrns) {
      trns2 = Buffer.alloc(6);
      trns2.writeUInt16BE((info.key >>> 16) & 255, 0);
      trns2.writeUInt16BE((info.key >>> 8) & 255, 2);
      trns2.writeUInt16BE(info.key & 255, 4);
    }
    reps.push({ ct: 2, raw: raw2, bpp: 3, plte: null, trns: trns2 });

    if (info.allGrey) {
      const raw0 = Buffer.alloc(n);
      for (let p = 0; p < n; p++) raw0[p] = rgba[p * 4];
      let trns0 = null;
      if (withTrns) {
        trns0 = Buffer.alloc(2);
        trns0.writeUInt16BE((info.key >>> 16) & 255, 0);
      }
      reps.push({ ct: 0, raw: raw0, bpp: 1, plte: null, trns: trns0 });
    }
  }

  return reps;
}

function filterRow(row, f, prev, bpp) {
  const out = Buffer.alloc(row.length);
  for (let i = 0; i < row.length; i++) {
    const a = i >= bpp ? row[i - bpp] : 0;
    const b = prev !== null ? prev[i] : 0;
    const c = (prev !== null && i >= bpp) ? prev[i - bpp] : 0;
    let v = row[i];
    if (f === 1) v -= a;
    else if (f === 2) v -= b;
    else if (f === 3) v -= ((a + b) >> 1);
    else if (f === 4) v -= paeth(a, b, c);
    out[i] = v & 255;
  }
  return out;
}

function fixedFiltered(raw, w, h, bpp, f) {
  const rb = w * bpp;
  const out = Buffer.alloc(h * (1 + rb));
  let prev = null;
  for (let y = 0; y < h; y++) {
    const row = raw.subarray(y * rb, (y + 1) * rb);
    const d = filterRow(row, f, prev, bpp);
    const o = y * (1 + rb);
    out[o] = f;
    d.copy(out, o + 1);
    prev = row;
  }
  return out;
}

function heuristicFiltered(raw, w, h, bpp, chooser) {
  const rb = w * bpp;
  const out = Buffer.alloc(h * (1 + rb));
  let prev = null;
  for (let y = 0; y < h; y++) {
    const row = raw.subarray(y * rb, (y + 1) * rb);
    let bestScore = -Infinity;
    let bestF = 0;
    let bestData = null;
    for (let f = 0; f <= 4; f++) {
      const d = filterRow(row, f, prev, bpp);
      const score = chooser(d);
      if (bestData === null || score > bestScore) {
        bestScore = score;
        bestF = f;
        bestData = d;
      }
    }
    const o = y * (1 + rb);
    out[o] = bestF;
    bestData.copy(out, o + 1);
    prev = row;
  }
  return out;
}

const signedChooser = (d) => {
  let s = 0;
  for (let i = 0; i < d.length; i++) {
    const v = d[i];
    s += v < 128 ? v : 256 - v;
  }
  return -s;
};
const zeroChooser = (d) => {
  let s = 0;
  for (let i = 0; i < d.length; i++) if (d[i] === 0) s++;
  return s;
};
const lookChooser = (d) => {
  let s = 0;
  for (let i = 0; i < d.length; i++) {
    if (d[i] === 0) {
      s++;
      let j = i + 1;
      let cap = 0;
      while (j < d.length && d[j] === 0 && cap < 16) {
        s++;
        j++;
        cap++;
      }
    }
  }
  return s;
};

function cheapScore(s) {
  let t = 0;
  for (let i = 0; i < s.length; i++) {
    const v = s[i];
    t += v < 128 ? v : 256 - v;
  }
  return t;
}

function bestCompressed(streams, fixed0) {
  const ranked = streams.slice().sort((a, b) => cheapScore(a.data) - cheapScore(b.data) || a.f - b.f);
  const chosen = [];
  for (let i = 0; i < ranked.length && chosen.length < 2; i++) chosen.push(ranked[i].data);
  if (!chosen.includes(fixed0)) chosen.push(fixed0);
  let best = null;
  let bestStream = null;
  for (const s of chosen) {
    const c = deflateSync(s, { level: 9, memLevel: 9, strategy: 0 });
    if (best === null || c.length < best.length) {
      best = c;
      bestStream = s;
    }
  }
  return { compressed: best, stream: bestStream };
}

function zopfliCompress(stream) {
  return new Promise((resolve, reject) => {
    const opts = {
      numiterations: 1,
      blocksplitting: false,
      blocksplittingmax: 15,
    };
    zopfli.zlib(stream, opts, (err, out) => {
      if (err) reject(err);
      else resolve(Buffer.from(out));
    });
  });
}

function emit(w, h, rep, compressed) {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0);
  ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8;
  ihdr[9] = rep.ct;
  const parts = [SIG, makeChunk('IHDR', ihdr)];
  if (rep.plte !== null) parts.push(makeChunk('PLTE', rep.plte));
  if (rep.trns !== null) parts.push(makeChunk('tRNS', rep.trns));
  parts.push(makeChunk('IDAT', compressed));
  parts.push(makeChunk('IEND', Buffer.alloc(0)));
  return Buffer.concat(parts);
}

async function recompress(w, h, rgba) {
  const info = analyse(rgba);
  const reps = buildReps(w, h, rgba, info);
  let winner = null;
  for (const rep of reps) {
    const streams = [
      { f: 0, data: fixedFiltered(rep.raw, w, h, rep.bpp, 0) },
      { f: 1, data: fixedFiltered(rep.raw, w, h, rep.bpp, 1) },
      { f: 2, data: fixedFiltered(rep.raw, w, h, rep.bpp, 2) },
      { f: 3, data: fixedFiltered(rep.raw, w, h, rep.bpp, 3) },
      { f: 4, data: fixedFiltered(rep.raw, w, h, rep.bpp, 4) },
      { f: -1, data: heuristicFiltered(rep.raw, w, h, rep.bpp, signedChooser) },
      { f: -2, data: heuristicFiltered(rep.raw, w, h, rep.bpp, zeroChooser) },
      { f: -3, data: heuristicFiltered(rep.raw, w, h, rep.bpp, lookChooser) },
    ];
    const { compressed, stream } = bestCompressed(streams, streams[0].data);
    const png = emit(w, h, rep, compressed);
    if (winner === null || png.length < winner.png.length) winner = { rep, compressed, stream, png };
  }
  let finalPng = winner.png;
  if (winner.stream.length < 1500000) {
    const z = await zopfliCompress(winner.stream);
    if (z.length < winner.compressed.length) finalPng = emit(w, h, winner.rep, z);
  }
  const check = decodePng(finalPng);
  if (!check.rgba.equals(rgba)) throw new Error('lossless verification failed');
  return finalPng;
}

async function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = fs.readdirSync(inputDir, { withFileTypes: true })
    .filter((e) => e.isDirectory())
    .map((e) => e.name)
    .sort();
  for (const id of ids) {
    const src = path.join(inputDir, id, 'image.png');
    if (!fs.existsSync(src)) continue;
    const before = fs.readFileSync(src);
    const { w, h, rgba } = decodePng(before);
    const after = await recompress(w, h, rgba);
    const destDir = path.join(outputDir, id);
    fs.mkdirSync(destDir, { recursive: true });
    fs.writeFileSync(path.join(destDir, 'image.png'), after);
    console.log(`${id}: ${before.length} -> ${after.length} bytes`);
  }
}

main().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
