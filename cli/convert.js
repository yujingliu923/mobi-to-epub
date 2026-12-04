#!/usr/bin/env node
// Command-line batch converter: the same code as the web page, run in Node.
//   node cli/convert.js book.mobi [more.azw3 ...] [-o out_dir] [--legacy]
// --legacy  for dual-format files, convert the older MOBI 6 version instead of KF8
const fs = require('fs');
const path = require('path');
const { JSDOM } = require('jsdom');

const win = new JSDOM('').window; // the converter needs DOMParser and XMLSerializer
globalThis.DOMParser = win.DOMParser;
globalThis.XMLSerializer = win.XMLSerializer;
require('../src/mobi2epub.js');

const args = process.argv.slice(2);
let outDir = null, legacy = false;
const inputs = [];
for (let i = 0; i < args.length; i++) {
  if (args[i] === '-o' || args[i] === '--out') outDir = args[++i];
  else if (args[i] === '--legacy') legacy = true;
  else if (args[i] === '-h' || args[i] === '--help') { inputs.length = 0; break; }
  else inputs.push(args[i]);
}
if (!inputs.length) {
  console.log('Usage: node cli/convert.js book.mobi [more files] [-o out_dir] [--legacy]');
  process.exit(1);
}

(async () => {
  let failed = 0;
  for (const file of inputs) {
    const dir = outDir || path.dirname(file);
    fs.mkdirSync(dir, { recursive: true });
    const out = path.join(dir, path.basename(file).replace(/\.[^.]+$/, '') + '.epub');
    try {
      const r = await globalThis.Mobi2Epub.convert(fs.readFileSync(file), { legacy });
      fs.writeFileSync(out, r.epub);
      console.log(`ok    ${file} -> ${out}  [${r.info.format}; ${r.info.files} files, ${r.info.images} images]`);
      for (const w of r.warnings) console.log(`      note: ${w}`);
    } catch (e) {
      failed++;
      console.log(`fail  ${file}: ${e.message}`);
    }
  }
  process.exit(failed ? 1 : 0);
})();
