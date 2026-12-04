/* mobi2epub.js — https://github.com/yujingliu923/mobi-to-epub
 * SPDX-License-Identifier: GPL-3.0-or-later
 * Format handling follows the reverse-engineering in KindleUnpack (GPL-3.0) and Calibre (GPL-3.0).
 *
 * Convert MOBI / AZW3 / AZW / PRC e-books to EPUB without altering their content.
 * Runs entirely in the browser (or Node with a DOM shim). No network, no dependencies.
 * Handles: PalmDOC, HUFF/CDIC and uncompressed text; MOBI 6 (legacy) and KF8 (AZW3) books,
 * including dual-format files; images, embedded (and obfuscated) fonts, CSS, SVG flows,
 * internal links, NCX table of contents, guide, metadata and cover. */
(function (root) {
'use strict';

const NULL = 0xFFFFFFFF;
class ConvertError extends Error { constructor(m) { super(m); this.name = 'ConvertError'; } }

/* ---------- byte helpers ---------- */
const u16 = (d, o) => ((d[o] << 8) | d[o + 1]) >>> 0;
const u32 = (d, o) => (o + 4 > d.length ? NULL : (d[o] * 16777216) + ((d[o + 1] << 16) | (d[o + 2] << 8) | d[o + 3]));
function ascii(d, o, n) { let s = ''; const e = Math.min(d.length, o + n); for (let i = o; i < e; i++) s += String.fromCharCode(d[i]); return s; }
function bin(u8) { let s = ''; for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000)); return s; }
function unbin(s) { const u = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i); return u; }
function concat(list) { let n = 0; for (const a of list) n += a.length; const o = new Uint8Array(n); let p = 0; for (const a of list) { o.set(a, p); p += a.length; } return o; }
const enc = new TextEncoder();
const decoderFor = cp => new TextDecoder(cp === 65001 ? 'utf-8' : 'windows-1252');
const pad = (n, w) => String(n).padStart(w, '0');
const B32 = '0123456789ABCDEFGHIJKLMNOPQRSTUV';
function b32(s) { let v = 0; for (const c of String(s).toUpperCase()) { const d = B32.indexOf(c); if (d < 0) return NaN; v = v * 32 + d; } return v; }
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const BAD_XML_CHARS = /[\x00-\x08\x0B\x0C\x0E-\x1F\uFFFE\uFFFF]/g;
const reEsc = s => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

let _dp, _xs;
const parser = () => (_dp ||= new root.DOMParser());
const serializer = () => (_xs ||= new root.XMLSerializer());
function unescapeEntities(s) {
  if (!/&/.test(s)) return s;
  return parser().parseFromString('<!DOCTYPE html><body>' + s.replace(/</g, '&lt;'), 'text/html').body.textContent;
}

/* ---------- Palm database ---------- */
function readPDB(d) {
  if (d.length < 86) throw new ConvertError('This file is too small to be an e-book.');
  const magic = ascii(d, 0, 4);
  if (magic === 'TPZ0') throw new ConvertError('This is a Topaz book, which this tool cannot read.');
  if (magic === 'PK\x03\x04') throw new ConvertError(ascii(d, 30, 28) === 'mimetypeapplication/epub+zip' ? 'This file is already an EPUB.' : 'This is a ZIP archive (KFX-ZIP or similar), not a MOBI/AZW3 book.');
  if (magic === 'CONT' || ascii(d, 0, 8) === '\xeaDRMION\xee') throw new ConvertError('This is a KFX book, a newer Kindle format this tool cannot read.');
  const ident = ascii(d, 60, 8);
  const n = u16(d, 76);
  if (!n || 78 + n * 8 > d.length) throw new ConvertError('This file is not a MOBI/AZW book (bad record table).');
  const offs = []; for (let i = 0; i < n; i++) offs.push(Math.min(u32(d, 78 + 8 * i), d.length));
  const records = offs.map((a, i) => d.subarray(a, i + 1 < n ? Math.max(a, offs[i + 1]) : d.length));
  return { name: ascii(d, 0, 32).replace(/\0[\s\S]*$/, ''), ident, records };
}

/* ---------- MOBI header + EXTH ---------- */
function parseHeader(pdb, start) {
  const r = pdb.records[start];
  if (!r || r.length < 16) throw new ConvertError('The book header is missing or damaged.');
  const h = { start, compression: u16(r, 0), textLength: u32(r, 4), textRecords: u16(r, 8), crypto: u16(r, 12),
    exth: {}, version: 0, codepage: 1252, extraFlags: 0, ncx: NULL, skel: NULL, frag: NULL, guide: NULL, fdst: NULL,
    firstImage: NULL, huff: NULL, huffCount: 0, locale: 0, fullName: null, mobi: false };
  if (ascii(r, 16, 4) !== 'MOBI') return h;
  h.mobi = true;
  const len = u32(r, 20), end = Math.min(16 + len, r.length);
  h.codepage = u32(r, 28); h.version = u32(r, 36);
  const f = o => (o + 4 <= end ? u32(r, o) : NULL);
  const rel = v => (v === NULL ? NULL : v + start);
  const tOff = f(0x54), tLen = f(0x58);
  if (tOff !== NULL && tLen !== NULL && tOff + tLen <= r.length) h.fullName = r.subarray(tOff, tOff + tLen);
  h.locale = f(0x5C);
  const minVersion = f(0x68);
  h.firstImage = rel(f(0x6C));
  h.huff = rel(f(0x70)); h.huffCount = f(0x74) === NULL ? 0 : f(0x74);
  const exthFlags = f(0x80);
  if (len >= 0xE4 && minVersion !== NULL && minVersion >= 5 && r.length >= 0xF4) h.extraFlags = u16(r, 0xF2);
  if (16 + len >= 0xF8) h.ncx = rel(f(0xF4));
  if (h.version >= 8 || start > 0) {
    h.frag = rel(f(0xF8)); h.skel = rel(f(0xFC)); h.guide = rel(f(0x104));
    const fdst = f(0xC0), cnt = f(0xC4);
    h.fdst = (cnt === NULL || cnt <= 1) ? NULL : rel(fdst);
  }
  if (exthFlags !== NULL && (exthFlags & 0x40) && ascii(r, 16 + len, 4) === 'EXTH') {
    let p = 16 + len + 12; const count = u32(r, 16 + len + 8);
    for (let i = 0; i < count && p + 8 <= r.length; i++) {
      const type = u32(r, p), size = u32(r, p + 4);
      if (size < 8 || p + size > r.length) break;
      (h.exth[type] ||= []).push(r.subarray(p + 8, p + size));
      p += size;
    }
  }
  return h;
}
const exthStrs = (h, t, dec) => (h.exth[t] || []).map(b => dec.decode(b).replace(BAD_XML_CHARS, '').trim()).filter(Boolean);
function exthInt(h, t) {
  const b = (h.exth[t] || [])[0]; if (!b) return null;
  if (b.length === 4) return u32(b, 0); if (b.length === 2) return u16(b, 0); if (b.length === 1) return b[0];
  return null;
}

/* ---------- decompression ---------- */
function palmdoc(src) {
  let out = new Uint8Array(Math.max(8192, src.length * 3)), o = 0;
  const grow = n => { if (o + n > out.length) { const b = new Uint8Array((o + n) * 2); b.set(out.subarray(0, o)); out = b; } };
  for (let p = 0; p < src.length;) {
    const c = src[p++];
    if (c >= 1 && c <= 8) { grow(c); for (let k = 0; k < c && p < src.length; k++) out[o++] = src[p++]; }
    else if (c < 128) { grow(1); out[o++] = c; }
    else if (c >= 192) { grow(2); out[o++] = 32; out[o++] = c ^ 128; }
    else if (p < src.length) {
      const x = (c << 8) | src[p++], m = (x >> 3) & 0x7FF, n = (x & 7) + 3;
      grow(n); for (let k = 0; k < n; k++, o++) out[o] = o - m >= 0 ? out[o - m] : 0;
    }
  }
  return out.slice(0, o);
}

function huffcdic(recs) {
  const huff = recs[0];
  if (!huff || ascii(huff, 0, 8) !== 'HUFF\0\0\0\x18') throw new ConvertError('The HUFF/CDIC compression tables are damaged.');
  const P = []; for (let i = 0; i <= 32; i++) P.push(Math.pow(2, i));
  const off1 = u32(huff, 8), off2 = u32(huff, 12);
  const dLen = new Uint8Array(256), dTerm = new Uint8Array(256), dMax = new Float64Array(256);
  for (let i = 0; i < 256; i++) {
    const v = u32(huff, off1 + 4 * i), cl = v & 0x1F;
    dLen[i] = cl; dTerm[i] = v & 0x80 ? 1 : 0; dMax[i] = (Math.floor(v / 256) + 1) * P[32 - cl] - 1;
  }
  const minC = new Float64Array(33), maxC = new Float64Array(33); maxC[0] = P[32] - 1;
  for (let cl = 1; cl <= 32; cl++) {
    minC[cl] = u32(huff, off2 + 8 * (cl - 1)) * P[32 - cl];
    maxC[cl] = (u32(huff, off2 + 8 * (cl - 1) + 4) + 1) * P[32 - cl] - 1;
  }
  const dict = [];
  for (let k = 1; k < recs.length; k++) {
    const c = recs[k];
    if (!c || ascii(c, 0, 8) !== 'CDIC\0\0\0\x10') throw new ConvertError('The HUFF/CDIC dictionary is damaged.');
    const phrases = u32(c, 8), bits = u32(c, 12), n = Math.min(P[Math.min(bits, 32)], phrases - dict.length);
    for (let j = 0; j < n; j++) {
      const off = u16(c, 16 + 2 * j), blen = u16(c, 16 + off);
      dict.push({ d: c.subarray(18 + off, 18 + off + (blen & 0x7FFF)), done: !!(blen & 0x8000) });
    }
  }
  const peek = (d, bit) => {
    const b = bit >>> 3, sh = bit & 7;
    const x = (d[b] || 0) * 16777216 + (((d[b + 1] || 0) << 16) | ((d[b + 2] || 0) << 8) | (d[b + 3] || 0));
    return sh ? (x * P[sh]) % P[32] + ((d[b + 4] || 0) >>> (8 - sh)) : x;
  };
  const bad = () => new ConvertError('The HUFF/CDIC-compressed text is damaged.');
  function unpack(data, depth) {
    if (depth > 40) throw bad();
    const out = []; let left = data.length * 8, pos = 0;
    for (;;) {
      const code = peek(data, pos), top = Math.floor(code / 16777216);
      let cl = dLen[top], mx = dMax[top];
      if (!cl) throw bad();
      if (!dTerm[top]) { while (cl < 32 && code < minC[cl]) cl++; mx = maxC[cl]; }
      pos += cl; left -= cl; if (left < 0) break;
      const e = dict[Math.floor((mx - code) / P[32 - cl])]; if (!e) throw bad();
      if (!e.done) { e.d = unpack(e.d, depth + 1); e.done = true; }
      out.push(e.d);
    }
    return concat(out);
  }
  return d => unpack(d, 0);
}

function readText(pdb, h) {
  let unpack;
  if (h.compression === 1) unpack = d => d;
  else if (h.compression === 2) unpack = palmdoc;
  else if (h.compression === 0x4448) unpack = huffcdic(pdb.records.slice(h.huff, h.huff + h.huffCount));
  else throw new ConvertError('Unknown text compression (type ' + h.compression + ').');
  const multibyte = h.extraFlags & 1; let trailers = 0;
  for (let f = h.extraFlags >> 1; f; f >>= 1) if (f & 1) trailers++;
  const chunks = [];
  for (let i = 1; i <= h.textRecords; i++) {
    const rec = pdb.records[h.start + i]; if (!rec) break;
    let end = rec.length;
    for (let t = 0; t < trailers && end > 0; t++) {
      let num = 0; for (let k = Math.max(0, end - 4); k < end; k++) { const v = rec[k]; if (v & 0x80) num = 0; num = num * 128 + (v & 0x7F); }
      end -= num;
    }
    if (multibyte && end > 0) end -= (rec[end - 1] & 3) + 1;
    chunks.push(unpack(rec.subarray(0, Math.max(0, end))));
  }
  return concat(chunks);
}

/* ---------- INDX (index) records ---------- */
function vwi(d, o) { let v = 0, n = 0; for (;;) { const b = d[o + n]; if (b === undefined) break; n++; v = v * 128 + (b & 0x7F); if (b & 0x80) break; } return [n, v]; }
function indxHeader(d) {
  const h = {}; ['len', 'nul1', 'type', 'gen', 'start', 'count', 'code', 'lng', 'total', 'ordt', 'ligt', 'nligt', 'nctoc'].forEach((k, i) => (h[k] = u32(d, 4 + 4 * i)));
  return h;
}
function readIndex(pdb, idx) {
  const res = { entries: [], cncx: new Map() };
  const d = idx === NULL ? null : pdb.records[idx];
  if (!d || ascii(d, 0, 4) !== 'INDX') return res;
  const hd = indxHeader(d);
  let recOff = 0;
  for (let j = 0; j < hd.nctoc && j < 64; j++) {
    const c = pdb.records[idx + hd.count + 1 + j]; if (!c) break;
    let o = 0;
    while (o < c.length && c[o] !== 0) { const s = o, [n, l] = vwi(c, o); o += n; res.cncx.set(s + recOff, c.subarray(o, o + l)); o += l; }
    recOff += 0x10000;
  }
  const tags = []; let cbCount = 0;
  if (ascii(d, hd.len, 4) === 'TAGX') {
    const first = u32(d, hd.len + 4); cbCount = u32(d, hd.len + 8);
    for (let i = 12; i < first; i += 4) tags.push([d[hd.len + i], d[hd.len + i + 1], d[hd.len + i + 2], d[hd.len + i + 3]]);
  }
  for (let i = idx + 1; i <= idx + hd.count && i < pdb.records.length; i++) {
    const r = pdb.records[i]; if (ascii(r, 0, 4) !== 'INDX') continue;
    const h2 = indxHeader(r), pos = [];
    for (let j = 0; j < h2.count; j++) pos.push(u16(r, h2.start + 4 + 2 * j));
    pos.push(h2.start);
    for (let j = 0; j < h2.count; j++) {
      const s = pos[j], tl = r[s];
      res.entries.push({ text: ascii(r, s + 1, tl), tags: tagMap(cbCount, tags, r, s + 1 + tl) });
    }
  }
  return res;
}
function tagMap(cbCount, table, d, start) {
  const found = []; let cbi = 0, p = start + cbCount;
  for (const [tag, vpe, mask0, endFlag] of table) {
    if (endFlag === 1) { cbi++; continue; }
    let mask = mask0, value = d[start + cbi] & mask;
    if (!value) continue;
    if (value === mask) {
      let bits = 0; for (let m = mask; m; m >>= 1) bits += m & 1;
      if (bits > 1) { const [n, v] = vwi(d, p); p += n; found.push([tag, null, v, vpe]); }
      else found.push([tag, 1, null, vpe]);
    } else { while (!(mask & 1)) { mask >>= 1; value >>= 1; } found.push([tag, value, null, vpe]); }
  }
  const map = new Map();
  for (const [tag, cnt, bytes, vpe] of found) {
    const vals = [];
    if (cnt !== null) for (let i = 0; i < cnt * vpe; i++) { const [n, v] = vwi(d, p); p += n; vals.push(v); }
    else { let used = 0; while (used < bytes) { const [n, v] = vwi(d, p); if (!n) break; p += n; used += n; vals.push(v); } }
    map.set(tag, vals);
  }
  return map;
}
const tv = (e, t, i = 0) => { const v = e.tags.get(t); return v && v.length > i ? v[i] : undefined; };

function readNCX(pdb, idx, dec) {
  const { entries, cncx } = readIndex(pdb, idx);
  return entries.map((e, num) => {
    const lab = cncx.get(tv(e, 3));
    const pf = e.tags.get(6);
    return { num, pos: tv(e, 1) ?? -1, level: tv(e, 4) ?? -1, child1: tv(e, 22) ?? -1, childn: tv(e, 23) ?? -1,
      fid: pf ? pf[0] : undefined, off: pf ? (pf[1] || 0) : 0,
      label: lab ? unescapeEntities(dec.decode(lab)).replace(BAD_XML_CHARS, '').trim() : '' };
  });
}
function buildTree(entries, hrefOf) {
  const mk = e => ({ label: e.label || 'Untitled', href: hrefOf(e), children: [] });
  if (!entries.some(e => e.level === 0)) return entries.map(mk).filter(n => n.href);
  const visit = (a, b, lvl) => {
    const out = [];
    if (lvl > 12) return out;
    for (let i = Math.max(0, a); i < b && i < entries.length; i++) {
      const e = entries[i]; if (e.level !== lvl) continue;
      const n = mk(e);
      if (e.child1 >= 0 && e.childn >= e.child1) n.children = visit(e.child1, e.childn + 1, lvl + 1);
      if (n.href) out.push(n); else out.push(...n.children);
    }
    return out;
  };
  return visit(0, entries.length, 0);
}

/* ---------- resources: images, fonts, media ---------- */
function sniffImage(d) {
  if (d.length > 3 && d[0] === 0xFF && d[1] === 0xD8 && d[2] === 0xFF) return ['jpg', 'image/jpeg'];
  if (d.length > 8 && d[0] === 0x89 && ascii(d, 1, 3) === 'PNG') return ['png', 'image/png'];
  const a = ascii(d, 0, 4);
  if (a === 'GIF8') return ['gif', 'image/gif'];
  if (a === 'RIFF' && ascii(d, 8, 4) === 'WEBP') return ['webp', 'image/webp'];
  if (d[0] === 0x42 && d[1] === 0x4D && d.length > 6 && ((d[2] | d[3] << 8 | d[4] << 16 | d[5] << 24) >>> 0) === d.length) return ['bmp', 'image/bmp'];
  return null;
}
async function inflate(u8) {
  if (typeof root.DecompressionStream === 'undefined') throw new Error('no DecompressionStream');
  const s = new Blob([u8]).stream().pipeThrough(new root.DecompressionStream('deflate'));
  return new Uint8Array(await new Response(s).arrayBuffer());
}
async function decodeFont(d) {
  const flags = u32(d, 8), dstart = u32(d, 12), xlen = u32(d, 16), xstart = u32(d, 20);
  let f = d.slice(dstart);
  if ((flags & 2) && xlen > 0) { const key = d.subarray(xstart, xstart + xlen), n = Math.min(f.length, 1040); for (let i = 0; i < n; i++) f[i] ^= key[i % xlen]; }
  if (flags & 1) f = await inflate(f);
  const m = ascii(f, 0, 4);
  if (m === '\0\x01\0\0' || m === 'true') return [f, 'ttf', 'font/ttf'];
  if (m === 'ttcf') return [f, 'ttc', 'font/collection'];
  if (m === 'OTTO') return [f, 'otf', 'font/otf'];
  if (m === 'wOFF') return [f, 'woff', 'font/woff'];
  if (m === 'wOF2') return [f, 'woff2', 'font/woff2'];
  return [f, 'ttf', 'font/ttf'];
}
async function readResources(pdb, base, ranges, warnings) {
  const res = new Map();
  for (const [a, b] of ranges) for (let i = a; i < b && i < pdb.records.length; i++) {
    const d = pdb.records[i]; if (!d || d.length < 4) continue;
    const idx = i - base + 1, tag = ascii(d, 0, 4);
    try {
      if (tag === 'FONT') {
        const [data, ext, mt] = await decodeFont(d);
        res.set(idx, { kind: 'font', dir: 'Fonts', name: `font${pad(idx, 5)}.${ext}`, mediaType: mt, data });
      } else if (tag === 'AUDI' || tag === 'VIDE') {
        const data = d.subarray(u32(d, 4));
        const mp4 = ascii(data, 4, 4) === 'ftyp';
        const ext = mp4 ? (tag === 'AUDI' ? 'm4a' : 'mp4') : tag === 'AUDI' ? 'mp3' : 'bin';
        const mt = mp4 ? (tag === 'AUDI' ? 'audio/mp4' : 'video/mp4') : tag === 'AUDI' ? 'audio/mpeg' : 'application/octet-stream';
        res.set(idx, { kind: 'media', dir: 'Misc', name: `media${pad(idx, 5)}.${ext}`, mediaType: mt, data });
      } else {
        const t = sniffImage(d);
        if (t) res.set(idx, { kind: 'image', dir: 'Images', name: `image${pad(idx, 5)}.${t[0]}`, mediaType: t[1], data: d });
      }
    } catch (e) { warnings.push(`Could not decode embedded ${tag === 'FONT' ? 'font' : 'resource'} #${idx}; it was left out.`); }
  }
  return res;
}

/* ---------- HTML helpers ---------- */
const XHTML_NS = 'http://www.w3.org/1999/xhtml';
function xhtmlPage({ title, lang, css = [], styles = [], body }) {
  return '<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n' +
    `<html xmlns="${XHTML_NS}" xmlns:epub="http://www.idpf.org/2007/ops" lang="${esc(lang)}" xml:lang="${esc(lang)}">\n<head>\n<title>${esc(title)}</title>\n` +
    css.map(h => `<link rel="stylesheet" type="text/css" href="${esc(h)}"/>\n`).join('') +
    styles.map(s => `<style type="text/css">${esc(s)}</style>\n`).join('') +
    `</head>\n${body}\n</html>\n`;
}
function isWellFormed(xml) {
  const doc = parser().parseFromString(xml, 'application/xhtml+xml');
  return !doc.getElementsByTagName('parsererror').length && !doc.getElementsByTagNameNS('*', 'parsererror').length;
}
const XML_ENT = { amp: 1, lt: 1, gt: 1, quot: 1, apos: 1 };
const entCache = new Map();
function fixEntities(s) {
  s = s.replace(/&([A-Za-z][A-Za-z0-9]{0,31});/g, (m, n) => {
    if (XML_ENT[n]) return m;
    if (!entCache.has(n)) entCache.set(n, unescapeEntities(m));
    const ch = entCache.get(n);
    return ch && ch !== m ? [...ch].map(c => '&#' + c.codePointAt(0) + ';').join('') : '&amp;' + n + ';';
  });
  return s.replace(/&(?!#\d+;|#x[0-9a-fA-F]+;|[A-Za-z][A-Za-z0-9]*;)/g, '&amp;');
}
const VOID = new Set(['area', 'base', 'br', 'col', 'embed', 'hr', 'img', 'input', 'link', 'meta', 'source', 'track', 'wbr', 'param']);
/* Make an (X)HTML string well-formed XML, touching it as little as possible. */
function ensureXHTML(s, notes) {
  s = s.replace(BAD_XML_CHARS, '')
    .replace(/^(\s*<\?xml[^>]*?encoding\s*=\s*)(["'])[^"']*\2/i, '$1$2utf-8$2')
    .replace(/<!DOCTYPE\s+html\b[^>]*>/i, '<!DOCTYPE html>')
    .replace(/<meta\s+charset\s*=\s*(["'])[^"']*\1/gi, '<meta charset=$1utf-8$1')
    .replace(/(<meta\b[^>]*content\s*=\s*["'][^"']*charset=)[\w-]+/gi, '$1utf-8')
    .replace(/<title>\s*<\/title>|<title\s*\/>/i, () => `<title>${esc(notes && notes.title || 'Untitled')}</title>`)
    .replace(/<html\b([^>]*)>/i, (m, a) => (/\sxmlns\s*=/.test(a) ? m : `<html xmlns="${XHTML_NS}"${a}>`));
  if (isWellFormed(s)) return s;
  const s2 = fixEntities(s);
  if (isWellFormed(s2)) return s2;
  // Last resort: re-serialise through the HTML parser (keeps text, structure and attributes).
  const pre = s.replace(/<\?xml[^>]*\?>/i, '').replace(/<([A-Za-z][\w:-]*)(\s[^<>]*?)?\/>/g, (m, t, a) => VOID.has(t.toLowerCase()) ? m : `<${t}${a || ''}></${t}>`);
  const doc = parser().parseFromString(pre, 'text/html');
  let out = serializer().serializeToString(doc.documentElement);
  if (!/xmlns:epub=/.test(out.slice(0, 400)) && /\sepub:/.test(out)) out = out.replace(/^<html\b/, '<html xmlns:epub="http://www.idpf.org/2007/ops"');
  out = '<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n' + out.replace(/\s(?:xmlns:[\w-]+|[\w-]+:[\w-]+)="[^"]*"/g, m => (/^\s(xmlns:(epub|xlink|svg|m)|xml:lang|xml:space|epub:\w+|xlink:href)=/.test(m) ? m : ''));
  if (notes) notes.repaired++;
  return out;
}
function firstHeading(xhtml) {
  const m = /<h[1-4][^>]*>([\s\S]*?)<\/h[1-4]>/i.exec(xhtml) || /<title>([\s\S]*?)<\/title>/i.exec(xhtml);
  const t = m ? unescapeEntities(m[1].replace(/<[^>]+>/g, '')).replace(/\s+/g, ' ').trim() : '';
  return t.length > 80 ? t.slice(0, 77) + '…' : t;
}

/* ---------- legacy MOBI 6 (MOBI 7 format) ---------- */
const FONT_SIZE = { 1: 'x-small', 2: 'small', 3: 'medium', 4: 'large', 5: 'x-large', 6: 'xx-large', 7: 'xxx-large' };
const FONT_WORD = { 'xx-small': 1, 'x-small': 2, small: 3, medium: 4, large: 5, 'x-large': 6, 'xx-large': 7 };
const unit = v => (/\d$/.test(v) ? v + 'px' : v);
const MOBI_CSS = '.mbp_pagebreak { page-break-before: always; break-before: page; margin: 0; }\nblockquote { margin: 0em 0em 0em 2em; }\np { margin: 0em; text-indent: 1.5em; }\nimg { max-width: 100%; height: auto; }\n';

function convertMobi7(pdb, h, ctx) {
  const dec = decoderFor(h.codepage), warnings = ctx.warnings;
  let s = bin(readText(pdb, h));
  const ncx = readNCX(pdb, h.ncx, dec);

  // guide references live in <head><guide>…</guide>
  const guideRaw = [];
  const gm = /<guide>([\s\S]*?)<\/guide>/i.exec(s.slice(0, 200000));
  if (gm) for (const r of gm[1].matchAll(/<reference\b[^>]*>/gi)) {
    const at = n => { const m = new RegExp('\\b' + n + '\\s*=\\s*(?:"([^"]*)"|\'([^\']*)\'|([^\\s>/]+))', 'i').exec(r[0]); return m ? (m[1] ?? m[2] ?? m[3]) : ''; };
    const fp = parseInt(at('filepos'), 10);
    if (!isNaN(fp)) guideRaw.push({ type: at('type'), title: dec.decode(unbin(at('title'))), pos: fp });
  }

  // insert anchors at every byte position something links to (positions are byte offsets in the raw text)
  const targets = new Set();
  for (const m of s.matchAll(/<[^<>]+filepos=['"]?(\d+)[^<>]*>/gi)) targets.add(parseInt(m[1], 10));
  for (const e of ncx) if (e.pos > 0) targets.add(e.pos);
  for (const g of guideRaw) if (g.pos > 0) targets.add(g.pos);
  const at = new Map();
  for (const p of targets) {
    if (p <= 0 || p > s.length) continue;
    let q = p; const lt = s.lastIndexOf('<', q - 1), gt = s.lastIndexOf('>', q - 1);
    if (lt > gt) q = lt; // inside a tag: anchor goes just before it
    if (!at.has(q)) at.set(q, []); at.get(q).push(p);
  }
  const out = []; let last = 0;
  for (const k of [...at.keys()].sort((a, b) => a - b)) { out.push(s.slice(last, k)); for (const p of at.get(k)) out.push(`<span id="filepos${p}"></span>`); last = k; }
  out.push(s.slice(last)); s = out.join('');
  s = s.replace(/<a([^>]*?)filepos=['"]?0*(\d+)['"]?([^>]*?)>/gi, '<a$1href="#filepos$2"$3>');

  let html = dec.decode(unbin(s)); s = null;
  html = html.replace(/<img\b[^>]*>/gi, tag => {
    const m = /\b(?:lo|hi)?recindex\s*=\s*['"]?(\d+)/i.exec(tag);
    if (!m) return tag;
    const href = ctx.ref(parseInt(m[1], 10));
    tag = tag.replace(/\s(?:lo|hi)?recindex\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>/]+)/gi, '');
    return href ? tag.replace(/\ssrc\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>/]+)/i, '').replace(/^<img/i, `<img src="${href}"`) : '';
  });
  html = html.replace(/<(?:video|audio)\b[^>]*>/gi, tag => {
    const m = /\smediarecindex\s*=\s*['"]?(\d+)/i.exec(tag), p = /\srecindex\s*=\s*['"]?(\d+)/i.exec(tag);
    tag = tag.replace(/\s(?:media)?recindex\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>/]+)/gi, '');
    const src = m && ctx.ref(parseInt(m[1], 10)), poster = p && ctx.ref(parseInt(p[1], 10));
    return tag.replace(/^<(\w+)/, `<$1${src ? ` src="${src}"` : ''}${poster ? ` poster="${poster}"` : ''}`);
  });
  html = html.replace(/<(x-)?metadata\b[\s\S]*?<\/(x-)?metadata>/gi, '')
    .replace(/<\/?(?:x-)?metadata\b[^>]*>/gi, '')
    .replace(/<guide>[\s\S]*?<\/guide>/gi, '')
    .replace(/<div height="0(pt|px|ex|em|%)?"><\/div>/g, '')
    .replace(/<br\s*>\s*<\/br>/gi, '<br/>')
    .replace(/<mbp: /g, '<mbp:')
    .replace(/<\?xml[^>]*>/g, '')
    .replace(/<\s*(\/?)\s*o:p[^>]*>/g, '')
    .replace(/((?:<(?:h\d+|i|b|u|em|small|big|strong|tt)>\s*)+)(<p\b[^>]*>)/gi, '$2$1')
    .replace(/(<\/p\s*>)\s*((?:<\/(?:h\d+|i|b|u|em|small|big|strong|tt)>\s*)+)/gi, '$2$1')
    .replace(/((?:<\/(?:blockquote|div)\s*>\s*)+)(<\/p\s*>)/gi, '$2$1')
    .replace(/(<p\b[^>]*>)\s*((?:<(?:blockquote|div)\b[^>]*>\s*)+)/gi, '$2$1')
    .replace(/(?:<\/?mbp:pagebreak\s*\/?>\s*)+/gi, '<mbp-pb></mbp-pb>')
    .replace(/<\/?(?:mbp|idx):[^>]*>/gi, '')
    .replace(/((?:<span id="filepos\d+"><\/span>)+)(\s*)<mbp-pb><\/mbp-pb>/g, '<mbp-pb></mbp-pb>$2$1')
    .replace(/<a(\s[^>]*)?\/>/gi, (m, a) => (a && /\S/.test(a) ? `<a${a}></a>` : ''))
    .replace(BAD_XML_CHARS, '');

  const doc = parser().parseFromString(html, 'text/html'); html = null;
  const headStyles = [...doc.querySelectorAll('head style')].map(e => e.textContent);
  cleanLegacyMarkup(doc);
  const RENAME = { font: 'span', center: 'div', strike: 's', tt: 'span', big: 'span' };
  const bodyXml = serializer().serializeToString(doc.body)
    .replace(/^<body xmlns="http:\/\/www\.w3\.org\/1999\/xhtml"/, '<body')
    .replace(/<(\/?)(font|center|strike|tt|big)(?=[\s>\/])/g, (m, sl, t) => '<' + sl + RENAME[t]);

  // split into files at Mobipocket page breaks (the original chapter boundaries)
  const pieces = splitXml(bodyXml);
  const isEmpty = p => !/<(?:img|svg|video|audio|object|table|hr|math|image)\b/.test(p) && !p.replace(/<[^>]*>/g, '').trim();
  const idsIn = p => [...p.matchAll(/\sid="([^"]*)"/g)].map(m => m[1]);
  let kept = [], carry = [];
  for (const p of pieces) {
    if (isEmpty(p)) { carry.push(...idsIn(p)); continue; }
    kept.push(carry.length ? p.replace(/^<body\b[^>]*>/, m => m + carry.map(id => `<span id="${id}"></span>`).join('')) : p);
    carry = [];
  }
  if (!kept.length) kept.push(pieces[0]);
  if (carry.length) kept[kept.length - 1] = kept[kept.length - 1].replace(/<\/body>\s*$/, carry.map(id => `<span id="${id}"></span>`).join('') + '</body>');
  if (kept.length > 300) { // e.g. dictionaries: thousands of tiny pages. Group them, keeping each break as a CSS page break.
    const merged = [];
    for (const p of kept) {
      const i = merged.length - 1;
      if (i >= 0 && merged[i].length + p.length < 250000) merged[i] = merged[i].replace(/<\/body>\s*$/, '') + '<div class="mbp_pagebreak"></div>' + p.replace(/^<body\b[^>]*>/, '');
      else merged.push(p);
    }
    kept = merged;
  }

  const files = kept.map((_, i) => `part${pad(i, 4)}.xhtml`);
  const where = new Map();
  kept.forEach((p, i) => {
    for (const id of idsIn(p)) if (!where.has(id)) where.set(id, i);
    for (const m of p.matchAll(/<a\b[^>]*?\sname="([^"]*)"/g)) if (!where.has(m[1])) where.set(m[1], i);
  });
  let broken = 0;
  kept = kept.map(p => p.replace(/(<a\b[^>]*?)\shref="(?![#]|[a-zA-Z][\w+.-]*:)[^"]*"/g, (m, pre) => { broken++; return pre; }));
  kept = kept.map((p, i) => p.replace(/(<a\b[^>]*?)\shref="#([^"]*)"/g, (m, pre, frag) => {
    const t = where.get(frag);
    if (t === undefined) { if (frag === 'filepos0') return `${pre} href="${files[0]}"`; broken++; return pre; }
    return t === i ? m : `${pre} href="${files[t]}#${frag}"`;
  }));
  if (broken) warnings.push(`${broken} link${broken > 1 ? 's' : ''} pointed outside the book text and ${broken > 1 ? 'were' : 'was'} unlinked.`);
  const hrefFor = pos => { const t = where.get('filepos' + pos); return t === undefined ? (pos <= 0 ? files[0] : null) : `${files[t]}#filepos${pos}`; };

  const docs = kept.map((bx, i) => {
    const page = xhtmlPage({ title: ctx.title, lang: ctx.lang, css: ['../Styles/mobi.css'], styles: headStyles, body: bx });
    return { name: files[i], xhtml: ensureXHTML(page, ctx.notes) };
  });
  const toc = buildTree(ncx, e => hrefFor(e.pos));
  const guide = guideRaw.map(g => ({ type: g.type, title: g.title, href: hrefFor(g.pos) })).filter(g => g.href);
  return { docs, css: [{ name: 'mobi.css', text: MOBI_CSS }], toc, guide };
}

/* Split serialised (well-formed) XHTML at <mbp-pb> markers, closing and re-opening the enclosing elements. */
function splitXml(xml) {
  const re = /<!--[\s\S]*?-->|<!\[CDATA\[[\s\S]*?\]\]>|<\?[\s\S]*?\?>|<(\/?)([A-Za-z_][\w:.-]*)((?:\s+[^\s=\/>]+\s*=\s*"[^"]*")*)\s*(\/?)>/g;
  const pieces = [], stack = []; let cur = [], last = 0, m;
  while ((m = re.exec(xml))) {
    const name = m[2]; if (!name) continue;
    if (name === 'mbp-pb') {
      cur.push(xml.slice(last, m.index)); last = re.lastIndex;
      if (!m[1]) {
        for (let i = stack.length - 1; i >= 0; i--) cur.push(`</${stack[i].name}>`);
        pieces.push(cur.join(''));
        cur = stack.map(t => t.open.replace(/\sid="[^"]*"/, ''));
      }
      continue;
    }
    if (m[4]) continue;
    if (m[1]) stack.pop(); else stack.push({ name, open: m[0] });
  }
  cur.push(xml.slice(last)); pieces.push(cur.join(''));
  return pieces;
}

function cleanLegacyMarkup(doc) {
  const sizes = new WeakMap();
  const parentSize = el => { for (let p = el.parentNode; p && p.nodeType === 1; p = p.parentNode) if (sizes.has(p)) return sizes.get(p); return 3; };
  for (const a of [...doc.body.attributes]) if (!/^(id|class|style|lang|dir)$/i.test(a.name)) doc.body.removeAttribute(a.name);
  for (const el of [...doc.body.querySelectorAll('*')]) {
    const tag = el.localName;
    if (tag.includes(':')) { el.replaceWith(...el.childNodes); continue; }
    const styles = [];
    const take = n => { const v = el.getAttribute(n); el.removeAttribute(n); return v == null ? null : v.trim(); };
    const tabular = /^(table|thead|tbody|tfoot|tr|td|th|col|colgroup|caption)$/.test(tag);
    for (const a of [...el.attributes]) if (/^on[a-z]+$/i.test(a.name)) el.removeAttribute(a.name);
    if (tabular || tag === 'img') {
      const va = take('valign'); if (va) styles.push('vertical-align: ' + va.toLowerCase());
      const bg = take('bgcolor'); if (bg) styles.push('background-color: ' + bg);
    }
    if (/^(td|th|table|col)$/.test(tag)) for (const n of ['width', 'height']) { const v = el.getAttribute(n); if (v != null && tag !== 'table' || (tag === 'table' && n === 'height' && v != null)) { el.removeAttribute(n); if (/\d/.test(v)) styles.push(n + ': ' + unit(v.trim())); } }
    if (tag === 'table' && el.hasAttribute('width')) { const v = take('width'); if (/\d/.test(v)) styles.push('width: ' + unit(v)); }
    if (tag !== 'table' && tag !== 'img' && el.hasAttribute('border')) { const bd = take('border'); if (/^\d+$/.test(bd)) styles.push(`border: ${bd}px solid`); }
    if (tag === 'li' && el.hasAttribute('value') && !(el.parentNode && el.parentNode.localName === 'ol')) el.removeAttribute('value');
    if (tag === 'img') {
      const bd = take('border'); if (bd && /^\d+$/.test(bd)) styles.push(`border: ${bd}px solid`);
      for (const n of ['width', 'height']) {
        const v = el.getAttribute(n); if (v == null) continue;
        if (/em$/i.test(v)) { const f = parseFloat(v); if (isNaN(f)) el.removeAttribute(n); else el.setAttribute(n, String(Math.round(f * 16 * 168.451 / 72))); }
        else if (/%$/.test(v)) el.removeAttribute(n);
        else if (/^\d+(\.\d+)?px$/i.test(v)) el.setAttribute(n, String(Math.round(parseFloat(v))));
      }
      const al = take('align'); if (al && /^(left|right)$/i.test(al)) styles.push('float: ' + al.toLowerCase());
      else if (al && /^(top|middle|bottom|baseline)$/i.test(al)) styles.push('vertical-align: ' + al.toLowerCase());
    } else if (tag === 'hr') {
      const w = take('width'); if (w) styles.push('width: ' + unit(w));
      const al = take('align'); if (al) styles.push(/left/i.test(al) ? 'margin-left: 0' : /right/i.test(al) ? 'margin-right: 0' : 'margin-left: auto; margin-right: auto');
    } else if (!tabular) {
      const al = take('align'); if (al) styles.push('text-align: ' + al.toLowerCase());
      const ht = take('height'); if (ht && /\d/.test(ht) && !/[<>]/.test(ht)) styles.push('margin-top: ' + unit(ht));
      const w = take('width');
      if (w && /\d/.test(w)) { styles.push('text-indent: ' + unit(w)); if (w.startsWith('-')) styles.push('margin-left: ' + unit(w.slice(1))); }
      if (tag !== 'body') el.removeAttribute('bgcolor');
    }
    if (tag === 'font') {
      const face = take('face'); if (face) styles.push(`font-family: "${face.replace(/"/g, '')}"`);
      const col = take('color'); if (col) styles.push('color: ' + col);
      const sz = take('size');
      let lvl = null;
      if (sz) {
        const z = sz.toLowerCase();
        if (/^[+-]\d+$/.test(z)) lvl = Math.max(1, Math.min(7, parentSize(el) + parseInt(z, 10)));
        else if (/^\d+$/.test(z)) lvl = Math.max(1, Math.min(7, parseInt(z, 10)));
        else if (FONT_WORD[z]) lvl = FONT_WORD[z];
        else if (/^\d/.test(z)) styles.push('font-size: ' + unit(z));
        if (lvl) styles.push('font-size: ' + FONT_SIZE[lvl]);
      }
      if (lvl) sizes.set(el, lvl);
    } else if (tag === 'center') styles.push('text-align: center');
    else if (tag === 'tt') styles.push('font-family: monospace');
    else if (tag === 'big') styles.push('font-size: larger');
    for (const a of [...el.attributes]) if (!/^[A-Za-z_][\w.-]*$/.test(a.name) && !/^(xml:lang|xml:space|epub:type)$/.test(a.name)) el.removeAttribute(a.name);
    el.removeAttribute('filepos');
    if (styles.length) { const old = el.getAttribute('style'); el.setAttribute('style', (old ? old.replace(/;?\s*$/, '; ') : '') + styles.join('; ')); }
    if (tag === 'a' && !el.attributes.length && !el.childNodes.length) el.remove();
  }
}

/* ---------- KF8 (AZW3) ---------- */
async function convertKF8(pdb, h, ctx) {
  const dec = decoderFor(h.codepage), warnings = ctx.warnings;
  const raw = bin(readText(pdb, h));
  let bounds = [0];
  const fd = h.fdst === NULL ? null : pdb.records[h.fdst];
  if (fd && ascii(fd, 0, 4) === 'FDST') { bounds = []; const n = u32(fd, 8); for (let i = 0; i < n; i++) bounds.push(u32(fd, 12 + 8 * i)); }
  bounds.push(raw.length);
  const flows = []; for (let i = 0; i + 1 < bounds.length; i++) flows.push(raw.slice(bounds[i], bounds[i + 1]));
  const text = flows[0] || '';

  const skel = readIndex(pdb, h.skel).entries.map((e, i) => ({ num: i, count: tv(e, 1) || 0, pos: tv(e, 6, 0) || 0, len: tv(e, 6, 1) || 0 }));
  const fi = readIndex(pdb, h.frag);
  const frags = fi.entries.map(e => ({ insert: parseInt(e.text, 10), idText: bin(fi.cncx.get(tv(e, 2)) || new Uint8Array(0)), file: tv(e, 3), start: tv(e, 6, 0) || 0, len: tv(e, 6, 1) || 0 }));

  const parts = [];
  if (!skel.length) parts.push({ name: 'part0000.xhtml', start: 0, end: text.length, s: text });
  let fp = 0;
  for (const sk of skel) {
    let base = sk.pos + sk.len, s = text.slice(sk.pos, base);
    for (let i = 0; i < sk.count && fp < frags.length; i++, fp++) {
      const f = frags[fp], slice = text.slice(base, base + f.len);
      let ins = f.insert - sk.pos;
      const head = s.slice(0, ins), tail = s.slice(ins);
      if (isNaN(ins) || ins < 0 || ins > s.length || tail.indexOf('>') < tail.indexOf('<') || head.lastIndexOf('>') < head.lastIndexOf('<')) {
        const aid = f.idText.slice(12, -2);
        const m = aid && new RegExp(`<[^>]*\\said\\s*=\\s*['"]${reEsc(aid)}['"][^>]*>`, 'i').exec(s);
        if (m) { ins = s.indexOf('>', m.index + 1) + 1 + f.start; f.insert = ins + sk.pos; }
        if (isNaN(ins) || ins < 0 || ins > s.length) { ins = s.length; f.insert = ins + sk.pos; }
      }
      s = s.slice(0, ins) + slice + s.slice(ins);
      base += f.len;
    }
    parts.push({ name: `part${pad(sk.num, 4)}.xhtml`, start: sk.pos, end: base, s });
  }

  // other flows: stylesheets and SVG
  const info = [null];
  for (let j = 1; j < flows.length; j++) {
    let f = flows[j]; const sv = /<svg[^>]*>/i.exec(f);
    if (sv) {
      if (/<image[^>]*>/i.test(f)) { info.push({ inline: true }); f = f.slice(sv.index); }
      else info.push({ dir: 'Images', name: `svgimg${pad(j, 4)}.svg`, mediaType: 'image/svg+xml' });
    } else if (f.includes('[CDATA[')) { info.push({ inline: true }); f = '<style type="text/css">\n' + f + '\n</style>\n'; }
    else info.push({ dir: 'Styles', name: `style${pad(j, 4)}.css`, mediaType: 'text/css' });
    flows[j] = f;
  }
  const usedFlows = new Set();
  const flowRef = n => { const x = info[n]; if (!x || x.inline) return null; usedFlows.add(n); return `../${x.dir}/${x.name}`; };
  const embedRe = /kindle:embed:([0-9A-V]+)(?:\?mime=[^'"\s)]*)?/gi;
  for (let j = 1; j < flows.length; j++) {
    flows[j] = flows[j].replace(embedRe, (m, n) => ctx.ref(b32(n)) || m)
      .replace(/kindle:flow:([0-9A-V]+)\?mime=[^'"\s)]*/gi, (m, n) => flowRef(b32(n)) || m);
  }

  // resolve kindle:pos:fid links against the untouched parts
  const orig = parts.map(p => p.s);
  const linked = parts.map(() => new Set());
  const partAt = pos => parts.findIndex(p => pos >= p.start && pos < p.end);
  function idAt(pi, pos) {
    const s = orig[pi]; let n = pos - parts[pi].start;
    const pgt = s.indexOf('>', n), plt = s.indexOf('<', n);
    if (pgt !== -1 && (plt === n || plt === -1 || pgt < plt)) n = pgt + 1;
    let end = n;
    for (;;) {
      const gt = s.lastIndexOf('>', end - 1); if (gt < 0) break;
      const lt = s.lastIndexOf('<', gt); if (lt < 0) break;
      const tag = s.slice(lt, gt + 1); end = lt;
      if (/^<body[\s>]/i.test(tag)) return '';
      if (/^<meta\s/i.test(tag)) continue;
      const m = /^<[^>]*\sid\s*=\s*['"]([^'"]*)['"]/i.exec(tag) || /^<[^>]*\sname\s*=\s*['"]([^'"]*)['"]/i.exec(tag);
      if (m) return m[1];
      const a = /^<[^>]+\said\s*=\s*['"]([^'"]+)['"]/i.exec(tag);
      if (a) { linked[pi].add(a[1]); return 'aid-' + a[1]; }
    }
    return '';
  }
  function resolve(fid, off) {
    const f = frags[fid]; if (!f || isNaN(off)) return null;
    let pi = partAt(f.insert + off);
    if (pi < 0) { const sk = skel[f.file]; pi = sk ? partAt(sk.pos) : -1; return pi < 0 ? null : parts[pi].name; }
    const id = idAt(pi, f.insert + off);
    return parts[pi].name + (id ? '#' + id : '');
  }
  let unresolved = 0;
  for (const p of parts) p.s = p.s.replace(/kindle:pos:fid:([0-9A-V]+):off:([0-9A-V]+)(?:\?[^'"\s<>)]*)?/gi, (m, a, b) => { const r = resolve(b32(a), b32(b)); if (!r) unresolved++; return r || '#'; });
  if (unresolved) warnings.push(`${unresolved} internal link${unresolved > 1 ? 's' : ''} could not be resolved.`);

  // TOC and guide resolve before aid markers are turned into ids
  const ncx = readNCX(pdb, h.ncx, dec);
  const toc = buildTree(ncx, e => (e.fid !== undefined ? resolve(e.fid, e.off) : null));
  const guide = [];
  const gi = readIndex(pdb, h.guide);
  for (const e of gi.entries) {
    const title = gi.cncx.get(tv(e, 1));
    const fid = tv(e, 6) ?? tv(e, 3), off = e.tags.has(6) ? (tv(e, 6, 1) || 0) : 0;
    const href = fid === undefined ? null : resolve(fid, off);
    if (href && e.text !== 'thumbimagestandard') guide.push({ type: e.text, title: title ? dec.decode(title) : e.text, href });
  }
  parts.forEach((p, pi) => {
    p.s = p.s.replace(/<[^>]*\said\s*=[^>]*>/gi, tag => {
      const hasId = /\sid\s*=/i.test(tag);
      return tag.replace(/\said\s*=\s*['"]([^'"]*)['"]/gi, (m, aid) => (!hasId && linked[pi].has(aid) ? ` id="aid-${aid}"` : ''));
    });
    p.s = p.s.replace(/<[^>]*\sdata-AmznPageBreak\s*=[^>]*>/gi, tag => {
      const m = /\sdata-AmznPageBreak\s*=\s*['"]([^'"]*)['"]/i.exec(tag); if (!m) return tag;
      tag = tag.replace(m[0], ''); const rule = `page-break-after:${m[1]}`;
      return /\sstyle\s*=\s*"/i.test(tag) ? tag.replace(/(\sstyle\s*=\s*")([^"]*)"/i, (x, a, v) => `${a}${v.replace(/;?\s*$/, ';')}${rule}"`) : tag.replace(/^<([\w:-]+)/, `<$1 style="${rule}"`);
    });
    p.s = p.s.replace(/<[^>]*kindle:flow:[^>]*>/gi, tag => {
      let inline = null;
      const t = tag.replace(/(['"])kindle:flow:([0-9A-V]+)\?mime=([^'"]+)\1/gi, (m, q, n) => {
        const num = b32(n), x = info[num]; if (!x) return m;
        if (x.inline) { inline = flows[num]; return m; }
        return q + flowRef(num) + q;
      });
      return inline ?? t;
    });
    p.s = p.s.replace(embedRe, (m, n) => ctx.ref(b32(n)) || m);
  });

  const docs = parts.map(p => {
    let x = dec.decode(unbin(p.s));
    if (!/^\s*<\?xml/.test(x)) x = '<?xml version="1.0" encoding="utf-8"?>\n' + x.replace(/^\s+/, '');
    return { name: p.name, xhtml: ensureXHTML(x, ctx.notes) };
  });
  const css = [], extra = [];
  for (const n of usedFlows) {
    const x = info[n], body = dec.decode(unbin(flows[n]));
    if (x.dir === 'Styles') css.push({ name: x.name, text: body }); else extra.push({ path: `${x.dir}/${x.name}`, mediaType: x.mediaType, data: enc.encode(body) });
  }

  return { docs, css, toc, guide, extra };
}

/* ---------- plain PalmDOC (.pdb / TEXtREAd) ---------- */
function convertPalmDoc(pdb, h, ctx) {
  const text = new TextDecoder('windows-1252').decode(readText(pdb, h)).replace(/\r\n?/g, '\n').replace(BAD_XML_CHARS, '');
  const paras = (/\n\s*\n/.test(text) ? text.split(/\n\s*\n/) : text.split('\n')).map(t => t.trim()).filter(Boolean);
  const docs = []; let buf = [], size = 0;
  const flush = () => { if (!buf.length) return; const name = `part${pad(docs.length, 4)}.xhtml`; docs.push({ name, xhtml: xhtmlPage({ title: ctx.title, lang: ctx.lang, body: '<body>\n' + buf.join('\n') + '\n</body>' }) }); buf = []; size = 0; };
  for (const p of paras) { const x = `<p>${esc(p).replace(/\n/g, '<br/>')}</p>`; buf.push(x); size += x.length; if (size > 150000) flush(); }
  flush();
  if (!docs.length) docs.push({ name: 'part0000.xhtml', xhtml: xhtmlPage({ title: ctx.title, lang: ctx.lang, body: '<body><p></p></body>' }) });
  return { docs, css: [], toc: [], guide: [] };
}

/* ---------- ZIP writer ---------- */
const CRC = (() => { const t = new Uint32Array(256); for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xEDB88320 ^ (c >>> 1) : c >>> 1; t[n] = c >>> 0; } return t; })();
function crc32(d) { let c = 0xFFFFFFFF; for (let i = 0; i < d.length; i++) c = CRC[(c ^ d[i]) & 255] ^ (c >>> 8); return (c ^ 0xFFFFFFFF) >>> 0; }
async function deflateRaw(u8) {
  const s = new Blob([u8]).stream().pipeThrough(new root.CompressionStream('deflate-raw'));
  return new Uint8Array(await new Response(s).arrayBuffer());
}
async function zip(files) {
  const canDeflate = typeof root.CompressionStream !== 'undefined';
  const now = new Date();
  const dosTime = (now.getHours() << 11) | (now.getMinutes() << 5) | (now.getSeconds() >> 1);
  const dosDate = ((now.getFullYear() - 1980) << 9) | ((now.getMonth() + 1) << 5) | now.getDate();
  const chunks = [], central = []; let offset = 0;
  for (const f of files) {
    const name = enc.encode(f.name), data = typeof f.data === 'string' ? enc.encode(f.data) : f.data;
    const crc = crc32(data);
    let method = 0, body = data;
    if (!f.store && canDeflate && data.length > 64) { const z = await deflateRaw(data); if (z.length < data.length) { method = 8; body = z; } }
    const lh = new DataView(new ArrayBuffer(30));
    lh.setUint32(0, 0x04034b50, true); lh.setUint16(4, 20, true); lh.setUint16(6, f.name === 'mimetype' ? 0 : 0x0800, true); lh.setUint16(8, method, true);
    lh.setUint16(10, dosTime, true); lh.setUint16(12, dosDate, true); lh.setUint32(14, crc, true);
    lh.setUint32(18, body.length, true); lh.setUint32(22, data.length, true); lh.setUint16(26, name.length, true); lh.setUint16(28, 0, true);
    chunks.push(new Uint8Array(lh.buffer), name, body);
    const ch = new DataView(new ArrayBuffer(46));
    ch.setUint32(0, 0x02014b50, true); ch.setUint16(4, 20, true); ch.setUint16(6, 20, true); ch.setUint16(8, f.name === 'mimetype' ? 0 : 0x0800, true); ch.setUint16(10, method, true);
    ch.setUint16(12, dosTime, true); ch.setUint16(14, dosDate, true); ch.setUint32(16, crc, true); ch.setUint32(20, body.length, true);
    ch.setUint32(24, data.length, true); ch.setUint16(28, name.length, true); ch.setUint32(42, offset, true);
    central.push(new Uint8Array(ch.buffer), name);
    offset += 30 + name.length + body.length;
  }
  const cdSize = central.reduce((n, c) => n + c.length, 0);
  const end = new DataView(new ArrayBuffer(22));
  end.setUint32(0, 0x06054b50, true); end.setUint16(8, files.length, true); end.setUint16(10, files.length, true);
  end.setUint32(12, cdSize, true); end.setUint32(16, offset, true);
  return concat([...chunks, ...central, new Uint8Array(end.buffer)]);
}

/* ---------- metadata ---------- */
const LANGS = { 1: 'ar', 2: 'bg', 3: 'ca', 4: 'zh', 5: 'cs', 6: 'da', 7: 'de', 8: 'el', 9: 'en', 10: 'es', 11: 'fi', 12: 'fr', 13: 'he', 14: 'hu', 15: 'is', 16: 'it', 17: 'ja', 18: 'ko', 19: 'nl', 20: 'no', 21: 'pl', 22: 'pt', 24: 'ro', 25: 'ru', 26: 'hr', 27: 'sk', 28: 'sq', 29: 'sv', 30: 'th', 31: 'tr', 32: 'ur', 33: 'id', 34: 'uk', 35: 'be', 36: 'sl', 37: 'et', 38: 'lv', 39: 'lt', 41: 'fa', 42: 'vi', 43: 'hy', 44: 'az', 45: 'eu', 47: 'mk', 54: 'af', 55: 'ka', 56: 'fo', 57: 'hi', 62: 'ms', 63: 'kk', 65: 'sw', 67: 'uz', 69: 'bn', 70: 'pa', 71: 'gu', 73: 'ta', 74: 'te', 75: 'kn', 76: 'ml', 78: 'mr', 79: 'sa', 97: 'ne' };
function localeLang(loc) {
  if (loc == null || loc === NULL) return null;
  const id = loc & 0xFF, sub = (loc >> 10) & 0xFF, l = LANGS[id];
  if (l === 'zh') return { 1: 'zh-TW', 2: 'zh-CN', 3: 'zh-HK', 4: 'zh-SG' }[sub] || 'zh';
  return l || null;
}
function uuid() {
  if (root.crypto && root.crypto.randomUUID) return root.crypto.randomUUID();
  return 'xxxxxxxx-xxxx-4xxx-yxxx-xxxxxxxxxxxx'.replace(/[xy]/g, c => { const r = Math.random() * 16 | 0; return (c === 'x' ? r : (r & 3 | 8)).toString(16); });
}
const GUIDE_TYPES = new Set(['cover', 'title-page', 'toc', 'index', 'glossary', 'acknowledgements', 'bibliography', 'colophon', 'copyright-page', 'dedication', 'epigraph', 'foreword', 'loi', 'lot', 'notes', 'preface', 'text']);
const guideType = t => { t = String(t || '').toLowerCase(); if (t === 'start') return 'text'; return GUIDE_TYPES.has(t) || t.startsWith('other.') ? t : 'other.' + (t.replace(/[^\w.-]/g, '') || 'ref'); };

/* ---------- main entry point ---------- */
async function convert(input, opts = {}) {
  const bytes = input instanceof Uint8Array ? input : new Uint8Array(input);
  const pdb = readPDB(bytes);
  if (pdb.ident !== 'BOOKMOBI' && pdb.ident !== 'TEXtREAd') throw new ConvertError(`This file is not a MOBI/AZW3 book (type "${pdb.ident.replace(/[^\x20-\x7e]/g, '?')}").`);
  const warnings = [];
  const h0 = parseHeader(pdb, 0);
  if (h0.crypto) throw new ConvertError('This book is DRM-protected, so its text is encrypted and cannot be converted.');
  if (pdb.records[1] && ascii(pdb.records[1], 0, 4) === '%MOP') throw new ConvertError('This is a Print Replica (PDF-based) book, which has no reflowable text to convert.');

  let kf8 = null, boundary = null;
  if (h0.version >= 8) kf8 = h0;
  else {
    const b = exthInt(h0, 121);
    if (b && b !== NULL && b < pdb.records.length && ascii(pdb.records[b - 1] || new Uint8Array(0), 0, 8) === 'BOUNDARY') {
      try { const hk = parseHeader(pdb, b); if (hk.version >= 8 && !hk.crypto) { kf8 = hk; boundary = b; } } catch (e) { warnings.push('The KF8 section of this dual-format file is damaged; used the MOBI 6 section.'); }
    }
  }
  const useKF8 = !!kf8 && !opts.legacy;
  const h = useKF8 ? kf8 : h0;
  const format = !h0.mobi ? 'PalmDOC' : useKF8 ? (boundary ? 'Dual MOBI 6 + KF8 (used KF8)' : 'KF8 / AZW3') : (kf8 ? 'Dual MOBI 6 + KF8 (used MOBI 6)' : 'MOBI 6');
  const compression = { 1: 'none', 2: 'PalmDOC', 0x4448: 'HUFF/CDIC' }[h.compression] || 'unknown';
  const dec = decoderFor(h.codepage);

  // metadata
  const title = exthStrs(h, 503, dec)[0] || (h.fullName ? dec.decode(h.fullName).replace(BAD_XML_CHARS, '').trim() : '') || pdb.name.replace(/_/g, ' ') || 'Untitled';
  const lang = (exthStrs(h, 524, dec)[0] || localeLang(h.locale) || 'en').replace(/_/g, '-');
  const meta = {
    title, language: lang,
    creators: exthStrs(h, 100, dec), publisher: exthStrs(h, 101, dec)[0] || '', description: exthStrs(h, 103, dec)[0] || '',
    isbn: exthStrs(h, 104, dec)[0] || '', subjects: exthStrs(h, 105, dec), date: exthStrs(h, 106, dec)[0] || '',
    contributors: exthStrs(h, 108, dec), rights: exthStrs(h, 109, dec)[0] || '', asin: exthStrs(h, 113, dec)[0] || exthStrs(h, 504, dec)[0] || '',
    writingMode: exthStrs(h, 525, dec)[0] || '', direction: exthStrs(h, 527, dec)[0] || '', fixedLayout: exthStrs(h, 122, dec)[0] === 'true',
  };

  // resources
  let resources = new Map();
  const base = h0.firstImage;
  if (h0.mobi && base !== NULL && base < pdb.records.length) {
    const ranges = boundary ? [[base, boundary - 1]] : [[base, pdb.records.length]];
    if (boundary && useKF8 && kf8.firstImage !== NULL) ranges.push([kf8.firstImage, pdb.records.length]);
    resources = await readResources(pdb, base, ranges, warnings);
  }
  const used = new Set(); let missing = 0;
  const ctx = { title, lang, warnings, notes: { repaired: 0, title },
    ref(idx) { const r = resources.get(idx); if (!r) { missing++; return null; } used.add(idx); return `../${r.dir}/${r.name}`; } };

  let cover = null;
  const co = exthInt(h, 201);
  if (co !== null && co !== NULL && resources.has(co + 1)) cover = co + 1;
  else { const cu = /kindle:embed:([0-9A-V]+)/i.exec(exthStrs(h, 129, dec)[0] || ''); if (cu && resources.has(b32(cu[1]))) cover = b32(cu[1]); }
  if (cover && resources.get(cover).kind !== 'image') cover = null;

  // content
  let book;
  if (!h0.mobi) book = /<html|<body/i.test(bin(readText(pdb, h).subarray(0, 400))) ? convertMobi7(pdb, h, ctx) : convertPalmDoc(pdb, h, ctx);
  else if (useKF8) book = await convertKF8(pdb, h, ctx);
  else book = convertMobi7(pdb, h, ctx);
  if (ctx.notes.repaired) warnings.push(`${ctx.notes.repaired} file${ctx.notes.repaired > 1 ? 's were' : ' was'} not valid XHTML and ${ctx.notes.repaired > 1 ? 'were' : 'was'} re-serialised (text and structure kept).`);
  if (missing) warnings.push(`${missing} image or font reference${missing > 1 ? 's' : ''} pointed to missing data.`);
  if (cover) used.add(cover);

  // table of contents: from the book's NCX, else one entry per file
  let toc = book.toc;
  if (!toc.length) toc = book.docs.map((d, i) => ({ label: firstHeading(d.xhtml) || (book.docs.length > 1 ? `Section ${i + 1}` : title), href: d.name, children: [] }));
  const flat = []; (function walk(ns) { for (const n of ns) { flat.push(n); walk(n.children); } })(toc);

  // ---- package ----
  const id = meta.isbn ? 'urn:isbn:' + meta.isbn.replace(/[^\dXx]/g, '') : /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i.test(meta.asin) ? 'urn:uuid:' + meta.asin : meta.asin ? 'asin:' + meta.asin : 'urn:uuid:' + uuid();
  const items = [], files = [];
  const add = (path, mediaType, data, props, opt = {}) => { const iid = 'x' + path.replace(/[^\w]/g, '_'); items.push({ id: iid, path, mediaType, props }); files.push({ name: 'OEBPS/' + path, data, store: opt.store }); return iid; };
  const spine = [];
  for (const d of book.docs) {
    const props = [];
    if (/<svg[\s>]/i.test(d.xhtml)) props.push('svg');
    if (/<math[\s>]/i.test(d.xhtml)) props.push('mathml');
    if (/<script[\s>]|<[^>]+\son[a-z]+\s*=/i.test(d.xhtml)) props.push('scripted');
    if (/\s(?:src|href)\s*=\s*["']https?:/i.test(d.xhtml.replace(/<a\s[^>]*>/gi, ''))) props.push('remote-resources');
    spine.push(add('Text/' + d.name, 'application/xhtml+xml', d.xhtml, props.join(' ')));
  }
  for (const c of book.css) add('Styles/' + c.name, 'text/css', c.text);
  for (const x of book.extra || []) add(x.path, x.mediaType, x.data);
  let coverId = null, nImages = 0, nFonts = 0;
  for (const idx of [...used].sort((a, b) => a - b)) {
    const r = resources.get(idx);
    const iid = add(`${r.dir}/${r.name}`, r.mediaType, r.data, idx === cover ? 'cover-image' : '', { store: r.kind !== 'font' });
    if (idx === cover) coverId = iid;
    if (r.kind === 'image') nImages++; if (r.kind === 'font') nFonts++;
  }

  const navList = ns => `<ol>\n${ns.map(n => `<li><a href="Text/${esc(n.href)}">${esc(n.label)}</a>${n.children.length ? navList(n.children) : ''}</li>`).join('\n')}\n</ol>`;
  const land = book.guide.map(g => ({ t: guideType(g.type), ...g })).filter(g => ['toc', 'text', 'cover'].includes(g.t));
  const nav = xhtmlPage({ title, lang, body: `<body>\n<nav epub:type="toc" id="toc">\n<h1>Contents</h1>\n${navList(toc)}\n</nav>\n` +
    (land.length ? `<nav epub:type="landmarks" id="landmarks" hidden="hidden">\n<ol>\n${land.map(g => `<li><a epub:type="${g.t === 'text' ? 'bodymatter' : g.t}" href="Text/${esc(g.href)}">${esc(g.title || g.t)}</a></li>`).join('\n')}\n</ol>\n</nav>\n` : '') + '</body>' });
  add('nav.xhtml', 'application/xhtml+xml', nav, 'nav');

  let order = 0, depth = 0;
  const navPoints = (ns, d) => ns.map(n => { depth = Math.max(depth, d); order++; return `<navPoint id="np${order}" playOrder="${order}"><navLabel><text>${esc(n.label)}</text></navLabel><content src="Text/${esc(n.href)}"/>${navPoints(n.children, d + 1)}</navPoint>`; }).join('\n');
  const points = navPoints(toc, 1);
  const ncx = `<?xml version="1.0" encoding="utf-8"?>\n<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1" xml:lang="${esc(lang)}">\n<head>\n<meta name="dtb:uid" content="${esc(id)}"/>\n<meta name="dtb:depth" content="${depth}"/>\n<meta name="dtb:totalPageCount" content="0"/>\n<meta name="dtb:maxPageNumber" content="0"/>\n</head>\n<docTitle><text>${esc(title)}</text></docTitle>\n<navMap>\n${points}\n</navMap>\n</ncx>\n`;
  const ncxId = add('toc.ncx', 'application/x-dtbncx+xml', ncx);

  const modified = new Date().toISOString().replace(/\.\d+Z$/, 'Z');
  const dc = (t, v, extra = '') => (v ? `<dc:${t}${extra}>${esc(v)}</dc:${t}>\n` : '');
  let md = dc('identifier', id, ' id="bookid"') + dc('title', title) + dc('language', lang);
  meta.creators.forEach((c, i) => (md += dc('creator', c, ` id="creator${i + 1}"`)));
  meta.contributors.forEach(c => (md += dc('contributor', c)));
  md += dc('publisher', meta.publisher) + dc('description', meta.description) + dc('rights', meta.rights);
  meta.subjects.forEach(s => (md += dc('subject', s)));
  if (meta.date && /^\d{4}(-\d\d(-\d\d)?)?/.test(meta.date) && !/^0101-01-01/.test(meta.date)) md += dc('date', meta.date);
  if (meta.isbn && !id.startsWith('urn:isbn')) md += dc('identifier', 'urn:isbn:' + meta.isbn);
  md += `<meta property="dcterms:modified">${modified}</meta>\n`;
  if (coverId) md += `<meta name="cover" content="${coverId}"/>\n`;
  if (meta.writingMode) md += `<meta name="primary-writing-mode" content="${esc(meta.writingMode)}"/>\n`;
  if (meta.fixedLayout) md += '<meta property="rendition:layout">pre-paginated</meta>\n';
  const rtl = meta.direction === 'rtl' || /vertical-rl|horizontal-rl/.test(meta.writingMode);
  const guideXml = book.guide.length ? `<guide>\n${book.guide.map(g => `<reference type="${esc(guideType(g.type))}" title="${esc(g.title || g.type)}" href="Text/${esc(g.href)}"/>`).join('\n')}\n</guide>\n` : '';
  const opf = `<?xml version="1.0" encoding="utf-8"?>\n<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid" xml:lang="${esc(lang)}">\n<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">\n${md}</metadata>\n<manifest>\n` +
    items.map(it => `<item id="${it.id}" href="${esc(it.path)}" media-type="${it.mediaType}"${it.props ? ` properties="${it.props}"` : ''}/>`).join('\n') +
    `\n</manifest>\n<spine toc="${ncxId}"${rtl ? ' page-progression-direction="rtl"' : ''}>\n${spine.map(s => `<itemref idref="${s}"/>`).join('\n')}\n</spine>\n${guideXml}</package>\n`;

  const container = '<?xml version="1.0" encoding="utf-8"?>\n<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">\n<rootfiles>\n<rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/>\n</rootfiles>\n</container>\n';
  const epub = await zip([{ name: 'mimetype', data: 'application/epub+zip', store: true }, { name: 'META-INF/container.xml', data: container }, { name: 'OEBPS/content.opf', data: opf }, ...files]);

  const coverRes = cover ? resources.get(cover) : null;
  return {
    epub, meta, warnings,
    cover: coverRes ? { data: coverRes.data, mediaType: coverRes.mediaType } : null,
    info: { format, compression, encoding: h.codepage === 65001 ? 'UTF-8' : 'Windows-1252', files: book.docs.length, images: nImages, fonts: nFonts, tocEntries: flat.length, tocFromBook: book.toc.length > 0, hasLegacy: !!kf8 && !!boundary },
  };
}

root.Mobi2Epub = { convert, zip, ConvertError, _internal: { readPDB, parseHeader, readText, readIndex, palmdoc } };
})(typeof window !== 'undefined' ? window : globalThis);
