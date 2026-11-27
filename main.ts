// png-squeeze-01: squeeze 1280x720 screenshots into the smallest lossless PNG.
// Strategy: per-instance analysis (palette / grey / RGB(A) / tRNS key), per-row
// filter choice by brute force (each of the 5 PNG filters weighed by zlib at
// level 4 over the 32 KiB written before the row), then one zlib level 9 stream.
// Pure Node built-ins, deterministic, no clock, no network, no files outside
// /bot, /input, /output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { inflateSync, deflateSync } from 'node:zlib';

const W = 1280;
const H = 720;

// ---------------------------------------------------------------- CRC-32
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// --- DEFLATE length / distance code tables (RFC 1951) ---
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM = new Uint16Array(259);
const LEN_EBITS = new Uint8Array(259);
const LEN_EVAL = new Uint16Array(259);
for (let s = 0; s < 29; s++) {
  const base = LEN_BASE[s];
  let count = 1 << LEN_EXTRA[s];
  if (s === 27) count = 31; // code 284 covers 227..257; 258 is code 285
  if (s === 28) count = 1;
  for (let v = 0; v < count; v++) {
    const len = base + v;
    LEN_SYM[len] = 257 + s;
    LEN_EBITS[len] = LEN_EXTRA[s];
    LEN_EVAL[len] = v;
  }
}
const DIST_SYM = new Uint8Array(32769);
const DIST_EBITS = new Uint8Array(32769);
const DIST_EVAL = new Uint16Array(32769);
for (let s = 0; s < 30; s++) {
  for (let v = 0; v < 1 << DIST_EXTRA[s]; v++) {
    const d = DIST_BASE[s] + v;
    DIST_SYM[d] = s;
    DIST_EBITS[d] = DIST_EXTRA[s];
    DIST_EVAL[d] = v;
  }
}

// --- length-limited Huffman code lengths (package-merge) ---
function huffmanLengths(freqs, maxBits) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  const items = syms.map((i) => ({ f: freqs[i], s: [i] }));
  items.sort((a, b) => a.f - b.f);
  let prev = items;
  let last = prev;
  for (let level = 1; level < maxBits; level++) {
    const packaged = [];
    for (let i = 0; i + 1 < prev.length; i += 2) {
      packaged.push({ f: prev[i].f + prev[i + 1].f, s: prev[i].s.concat(prev[i + 1].s) });
    }
    const merged = [];
    let a = 0;
    let b = 0;
    while (a < packaged.length || b < items.length) {
      if (b >= items.length || (a < packaged.length && packaged[a].f <= items[b].f)) merged.push(packaged[a++]);
      else merged.push(items[b++]);
    }
    last = merged;
    prev = merged;
  }
  const take = Math.min(last.length, 2 * syms.length - 2);
  for (let i = 0; i < take; i++) for (const s of last[i].s) lengths[s]++;
  return lengths;
}

// --- canonical Huffman codes, bit-reversed for LSB-first output ---
function canonical(lengths) {
  const n = lengths.length;
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Uint16Array(maxLen + 1);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Uint16Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) {
    const l = lengths[i];
    if (!l) continue;
    let c = nextCode[l]++;
    let r = 0;
    for (let k = 0; k < l; k++) {
      r = (r << 1) | (c & 1);
      c >>= 1;
    }
    codes[i] = r;
  }
  return codes;
}

// --- bit writer (LSB-first) ---
class BitWriter {
  constructor() {
    this.buf = new Uint8Array(1 << 16);
    this.pos = 0;
    this.acc = 0;
    this.nbits = 0;
  }
  ensure(n) {
    if (this.pos + n > this.buf.length) {
      const nb = new Uint8Array(this.buf.length * 2);
      nb.set(this.buf.subarray(0, this.pos));
      this.buf = nb;
    }
  }
  put(val, len) {
    this.acc |= (val << this.nbits) >>> 0;
    this.nbits += len;
    if (this.nbits >= 16) {
      this.ensure(2);
      this.buf[this.pos] = this.acc & 0xff;
      this.buf[this.pos + 1] = (this.acc >>> 8) & 0xff;
      this.pos += 2;
      this.acc >>>= 16;
      this.nbits -= 16;
    }
  }
  finish() {
    while (this.nbits > 0) {
      this.ensure(1);
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  bytes() {
    return this.buf.subarray(0, this.pos);
  }
}

// --- match finding: hash chains over 3-byte sequences ---
function findMatches(view, n) {
  const mLen = new Int32Array(n);
  const mDist = new Int32Array(n);
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  for (let i = 0; i + 2 < n; i++) {
    const h = (Math.imul(((view[i] << 16) ^ (view[i + 1] << 8) ^ view[i + 2]) >>> 0, 2654435761) >>> 17) & 32767;
    let cand = head[h];
    let best = 2;
    let bestD = 0;
    let count = 0;
    const maxLen = Math.min(258, n - i);
    while (cand >= 0) {
      if (i - cand > 32768) break;
      const lim = best >= 32 ? 8 : best >= 8 ? 32 : 64;
      if (count >= lim) break;
      count++;
      if (
        view[cand] === view[i] &&
        view[cand + 1] === view[i + 1] &&
        view[cand + 2] === view[i + 2] &&
        (best < 3 || view[cand + best] === view[i + best])
      ) {
        let l = 3;
        while (l < maxLen && view[cand + l] === view[i + l]) l++;
        if (l > best) {
          best = l;
          bestD = i - cand;
          if (l >= maxLen) break;
        }
      }
      cand = prev[cand];
    }
    if (best >= 3) {
      mLen[i] = best;
      mDist[i] = bestD;
    }
    prev[i] = head[h];
    head[h] = i;
  }
  return { mLen, mDist };
}

// --- lazy parse: first frequency estimate ---
function lazyFreqs(view, n, mLen, mDist, litFreq, distFreq) {
  let i = 0;
  while (i < n) {
    const len = mLen[i];
    if (len >= 3) {
      const len2 = i + 1 < n ? mLen[i + 1] : 0;
      if (len2 > len) {
        litFreq[view[i]]++;
        i++;
        continue;
      }
      litFreq[LEN_SYM[len]]++;
      distFreq[DIST_SYM[mDist[i]]]++;
      i += len;
    } else {
      litFreq[view[i]]++;
      i++;
    }
  }
  litFreq[256]++;
}

// --- optimal parse (DP). ops: Int32Array, literal = byte 0..255, match = -len then dist ---
function dpParse(view, n, mLen, mDist, litLen, distLen) {
  const INF = 1e18;
  const cost = new Float64Array(n + 1);
  for (let i = 1; i <= n; i++) cost[i] = INF;
  const chLen = new Int32Array(n + 1);
  const chDist = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (ci === INF) continue;
    const cl = ci + litLen[view[i]];
    if (cl < cost[i + 1]) {
      cost[i + 1] = cl;
      chLen[i + 1] = 0;
    }
    const ml = mLen[i];
    if (ml >= 3) {
      const dsym = DIST_SYM[mDist[i]];
      const dc = distLen[dsym] + DIST_EBITS[mDist[i]];
      let j = ml;
      let tries = 0;
      while (j >= 3 && tries < 8) {
        const sym = LEN_SYM[j];
        const c = ci + litLen[sym] + LEN_EBITS[j] + dc;
        if (c < cost[i + j]) {
          cost[i + j] = c;
          chLen[i + j] = j;
          chDist[i + j] = mDist[i];
        }
        j = LEN_BASE[sym - 257] - 1;
        tries++;
      }
    }
  }
  const ops = new Int32Array(2 * n + 2);
  let o = ops.length;
  let p = n;
  while (p > 0) {
    const l = chLen[p];
    if (l === 0) {
      ops[--o] = view[p - 1];
      p--;
    } else {
      ops[--o] = chDist[p];
      ops[--o] = -l;
      p -= l;
    }
  }
  return ops.subarray(o);
}

function countOps(ops, litFreq, distFreq) {
  litFreq.fill(0);
  distFreq.fill(0);
  for (let i = 0; i < ops.length; i++) {
    const v = ops[i];
    if (v >= 0) litFreq[v]++;
    else {
      litFreq[LEN_SYM[-v]]++;
      distFreq[DIST_SYM[ops[++i]]]++;
    }
  }
  litFreq[256]++;
}

// --- RLE of code lengths for the dynamic header ---
function rleLengths(lengths) {
  const seq = [];
  const freq = new Uint32Array(19);
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    let run = 1;
    while (i + run < n && lengths[i + run] === v) run++;
    if (v === 0) {
      let z = run;
      while (z >= 11) {
        const take = Math.min(z, 138);
        seq.push([18, take - 11, 7]);
        freq[18]++;
        z -= take;
      }
      if (z >= 3) {
        seq.push([17, z - 3, 3]);
        freq[17]++;
        z = 0;
      }
      while (z > 0) {
        seq.push([0, 0, 0]);
        freq[0]++;
        z--;
      }
    } else {
      seq.push([v, 0, 0]);
      freq[v]++;
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        seq.push([16, take - 3, 2]);
        freq[16]++;
        r -= take;
      }
      while (r > 0) {
        seq.push([v, 0, 0]);
        freq[v]++;
        r--;
      }
    }
    i += run;
  }
  return { seq, freq };
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function compressBlock(bw, data, lo, hi, isLast) {
  const view = data.subarray(lo, hi);
  const n = view.length;
  const { mLen, mDist } = findMatches(view, n);
  const litFreq = new Uint32Array(286);
  const distFreq = new Uint32Array(30);
  lazyFreqs(view, n, mLen, mDist, litFreq, distFreq);
  let litLen = huffmanLengths(litFreq, 15);
  let distLen = huffmanLengths(distFreq, 15);
  if (distFreq.every((f) => f === 0)) distLen[0] = 1;
  // Two optimal-parse passes, rebuilding Huffman costs from the first parse.
  let ops = dpParse(view, n, mLen, mDist, litLen, distLen);
  countOps(ops, litFreq, distFreq);
  litLen = huffmanLengths(litFreq, 15);
  distLen = huffmanLengths(distFreq, 15);
  if (distFreq.every((f) => f === 0)) distLen[0] = 1;
  ops = dpParse(view, n, mLen, mDist, litLen, distLen);
  countOps(ops, litFreq, distFreq);
  litLen = huffmanLengths(litFreq, 15);
  distLen = huffmanLengths(distFreq, 15);
  if (distFreq.every((f) => f === 0)) distLen[0] = 1;

  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const allLens = new Uint8Array(hlit + hdist);
  allLens.set(litLen.subarray(0, hlit), 0);
  allLens.set(distLen.subarray(0, hdist), hlit);
  const { seq, freq } = rleLengths(allLens);
  const clLen = huffmanLengths(freq, 7);
  const clCode = canonical(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;

  const litCode = canonical(litLen);
  const distCode = canonical(distLen);
  bw.put(isLast ? 1 : 0, 1);
  bw.put(2, 2); // dynamic Huffman
  bw.put(hlit - 257, 5);
  bw.put(hdist - 1, 5);
  bw.put(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.put(clLen[CL_ORDER[k]], 3);
  for (const [sym, extra, ebits] of seq) {
    bw.put(clCode[sym], clLen[sym]);
    if (ebits) bw.put(extra, ebits);
  }
  for (let i = 0; i < ops.length; i++) {
    const v = ops[i];
    if (v >= 0) {
      bw.put(litCode[v], litLen[v]);
    } else {
      const len = -v;
      const dist = ops[++i];
      const sym = LEN_SYM[len];
      bw.put(litCode[sym], litLen[sym]);
      if (LEN_EBITS[len]) bw.put(LEN_EVAL[len], LEN_EBITS[len]);
      const dsym = DIST_SYM[dist];
      bw.put(distCode[dsym], distLen[dsym]);
      if (DIST_EBITS[dist]) bw.put(DIST_EVAL[dist], DIST_EBITS[dist]);
    }
  }
  bw.put(litCode[256], litLen[256]);
}

function deflateOptimal(data) {
  const bw = new BitWriter();
  const BLOCK = 500000;
  const nblocks = Math.max(1, Math.ceil(data.length / BLOCK));
  for (let b = 0; b < nblocks; b++) {
    const lo = b * BLOCK;
    const hi = Math.min(data.length, lo + BLOCK);
    compressBlock(bw, data, lo, hi, b === nblocks - 1);
  }
  bw.finish();
  const deflate = bw.bytes();
  const out = new Uint8Array(2 + deflate.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(deflate, 2);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 0xff;
  out[out.length - 3] = (ad >>> 16) & 0xff;
  out[out.length - 2] = (ad >>> 8) & 0xff;
  out[out.length - 1] = ad & 0xff;
  return out;
}


// ---------------------------------------------------------------- PNG write
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));
function pngOf(chunks) {
  let size = SIG.length;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------- PNG decode
// Input PNGs are colour type 6 stored, but decode generally (types 0/2/3/4/6).
function decodePng(bytes) {
  if (bytes.length < 8 || !SIG.every((b, i) => bytes[i] === b)) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`bad CRC in ${type}`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], interlace: data[12] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error(`unexpected chunk ${type}`);
  }
  if (!header || !ended || idat.length === 0) throw new Error('incomplete PNG');
  const { width, height, colourType } = header;
  const bpp = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error(`inflate gave ${raw.length}, expected ${expected}`);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        const pp = a + b - c;
        const pa = Math.abs(pp - a);
        const pb = Math.abs(pp - b);
        const pc = Math.abs(pp - c);
        samples[o + i] = raw[src + i] + (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
      }
    } else throw new Error(`bad filter ${ft} on row ${y}`);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i] * 3;
      rgba[d] = palette[e];
      rgba[d + 1] = palette[e + 1];
      rgba[d + 2] = palette[e + 2];
      rgba[d + 3] = trns !== null && samples[i] < trns.length ? trns[samples[i]] : 255;
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- analysis
// Colour key: r,g,b,a packed into one 32-bit number.
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const k = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
      const c = counts.get(k);
      if (c === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(k, 1);
      } else counts.set(k, c + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.entries()].map(([k, count]) => ({
        r: (k >>> 24) & 0xff,
        g: (k >>> 16) & 0xff,
        b: (k >>> 8) & 0xff,
        a: k & 0xff,
        word: k,
        count,
      }));
  return { opaque, grey, colours };
}

// One fully transparent value (grey or RGB) every non-opaque pixel shares,
// with no opaque pixel of that value: then a tRNS key replaces the alpha channel.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      const p = a + b - c;
      const pa = p > a ? p - a : a - p;
      const pb = p > b ? p - b : b - p;
      const pc = p > c ? p - c : c - p;
      out[i] = cur[i] - (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
    }
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Every row filtered by one fixed type.
function fixedRaw(samples, width, height, bpp, type) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  for (let y = 0; y < height; y++) {
    const at = y * (stride + 1);
    raw[at] = type;
    filterRow(type, samples.subarray(y * stride, (y + 1) * stride), y === 0 ? null : samples.subarray((y - 1) * stride, y * stride), bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}

// Per-row choice by minimum signed sum (fast heuristic).
function minsumRaw(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      const s = signedSum(trial[t]);
      if (s < best) {
        best = s;
        type = t;
      }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// Per-row choice by fewest distinct neighbouring byte pairs.
function pairsRaw(samples, width, height, bpp) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      stamp++;
      let n = 0;
      for (let i = 1; i < stride; i++) {
        const pair = (trial[t][i - 1] << 8) | trial[t][i];
        if (seen[pair] !== stamp) {
          seen[pair] = stamp;
          n++;
        }
      }
      if (n < best) {
        best = n;
        type = t;
      }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// ---------------------------------------------------------------- forms
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// Palette form: transparent entries first (by alpha), then by `order`.
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const k = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    indices[i] = index.get(k);
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function channelForm(rgba, info) {
  const { opaque, grey } = info;
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  return { colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns };
}

// ---------------------------------------------------------------- encode one image
function encodeImage(rgba, width, height) {
  const info = analyse(rgba);
  const forms = [];
  if (info.colours !== null) {
    forms.push({ form: paletteForm(rgba, info.colours, 'count'), filters: [0] });
    forms.push({ form: paletteForm(rgba, info.colours, 'luminance'), filters: [0, 1, 2, 4, 'minsum', 'pairs'] });
    if (info.grey) {
      forms.push({ form: channelForm(rgba, info), filters: [0, 1, 2, 3, 4, 'minsum', 'pairs'] });
    }
  } else {
    forms.push({ form: channelForm(rgba, info), filters: [0, 1, 2, 3, 4, 'minsum', 'pairs'] });
  }
  // Screen every form/filter with zlib level 9 (fast), then write the winner
  // with the optimal-parsing deflate, keeping zlib's stream when it is smaller.
  let best = null;
  for (const { form, filters } of forms) {
    const chunks = (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
    for (const choice of filters) {
      const raw = typeof choice === 'number' ? fixedRaw(form.samples, width, height, form.bpp, choice) : choice === 'minsum' ? minsumRaw(form.samples, width, height, form.bpp) : pairsRaw(form.samples, width, height, form.bpp);
      const zlib = deflateSync(raw, { level: 9, memLevel: 9 });
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) best = { form, raw, zlib, bytes };
    }
  }
  const optimal = deflateOptimal(best.raw);
  if (optimal.length < best.zlib.length) best = { ...best, zlib: optimal };
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', new Uint8Array(best.zlib)]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (width !== W || height !== H) throw new Error(`${id}: ${width}x${height}, expected ${W}x${H}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encodeImage(rgba, width, height));
}
