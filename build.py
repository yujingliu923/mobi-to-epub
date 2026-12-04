#!/usr/bin/env python3
"""Build index.html: inline src/mobi2epub.js and the sample book into src/page.html.

Run after editing anything in src/:  python3 build.py
"""
import base64
import pathlib

root = pathlib.Path(__file__).resolve().parent
page = (root / 'src' / 'page.html').read_text(encoding='utf-8')
core = (root / 'src' / 'mobi2epub.js').read_text(encoding='utf-8')
if '</script' in core.lower():
    raise SystemExit('src/mobi2epub.js must not contain "</script" (it is inlined into a <script> tag)')
sample = base64.b64encode((root / 'samples' / 'sample-book.mobi').read_bytes()).decode()
out = page.replace('/*__CORE__*/', core).replace('__SAMPLE_B64__', sample)
(root / 'index.html').write_text(out, encoding='utf-8')
print(f'wrote index.html ({len(out):,} bytes)')
