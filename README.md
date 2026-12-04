# MOBI to EPUB

Convert Kindle `.mobi`, `.azw3`, `.azw` and `.prc` books to EPUB **without changing their content**. It runs entirely in your browser, so your books are never uploaded anywhere.

**Use it here: https://yujingliu923.github.io/mobi-to-epub/**

Drop one or more books on the page and click **Download EPUB**. It also works offline: save `index.html` to your computer and open it in any modern browser.

## How it works

Most converters re-render a book. This tool unpacks what is already stored inside the Kindle file and repackages it as EPUB:

- **KF8 / AZW3 books** are rebuilt into their original XHTML files, with their own stylesheets, SVG and embedded fonts. Fonts that Kindle scrambles are unscrambled.
- **Older MOBI 6 books** are split into chapters at their page breaks. Their legacy Kindle layout attributes (`width`, `height`, `<font size>`, `<center>` and so on) become the equivalent CSS, so pages look the same.
- **Dual-format files** (MOBI 6 + KF8 in one file) use the richer KF8 version by default. A checkbox switches to the MOBI 6 version.
- **Also carried over:** images, internal links and footnotes, the table of contents (as an EPUB 3 nav and an EPUB 2 NCX), the cover, and the title, author, publisher, language, ISBN and description.
- **Text** is decoded from PalmDOC, HUFF/CDIC or uncompressed records exactly as stored, in UTF-8 or Windows-1252.

The output is EPUB 3 with an EPUB 2 table of contents included, so older readers can use it too.

## What it cannot open

- **DRM-protected books.** Most books bought from the Kindle Store are encrypted. The tool says so and stops; it does not remove DRM.
- **KFX and Topaz**, which are other Kindle formats.
- **Print Replica** (`.azw4`), which is a PDF inside a Kindle wrapper.

## Command line

For converting many books at once, the same converter runs in Node.js (version 18 or later):

```sh
git clone https://github.com/yujingliu923/mobi-to-epub.git
cd mobi-to-epub
npm install
node cli/convert.js book1.mobi book2.azw3 -o converted/
```

Add `--legacy` to convert the MOBI 6 version of dual-format files.

## Testing

The converter was checked against books made with Calibre in every Kindle variant (MOBI 6, KF8/AZW3, dual-format, compressed and uncompressed) and against the sample files from [libmobi](https://github.com/bfabiszewski/libmobi). Those samples cover HUFF/CDIC compression, Windows-1252 text, obfuscated fonts, audio/video, dictionaries and old PalmDOC files.

Every resulting EPUB passed [EPUBCheck](https://github.com/w3c/epubcheck) with no errors. The extracted text matched the source book, or Calibre's own reading of the file, character for character.

## Project layout

| Path | What it is |
| --- | --- |
| `index.html` | The finished, self-contained web page (generated; this is what GitHub Pages serves). |
| `src/mobi2epub.js` | The converter: MOBI/KF8 parsing, decompression and EPUB packaging. No dependencies. |
| `src/page.html` | The page template. |
| `samples/sample-book.mobi` | The small sample book the page converts when it opens. |
| `cli/convert.js` | Command-line wrapper. |
| `build.py` | Rebuilds `index.html` from `src/` and the sample. Run `python3 build.py` after editing. |

## Credits

The Kindle format details follow the reverse-engineering work in [KindleUnpack](https://github.com/kevinhendricks/KindleUnpack), [Calibre](https://github.com/kovidgoyal/calibre) and [libmobi](https://github.com/bfabiszewski/libmobi).

## License

GPL-3.0-or-later. See [LICENSE](LICENSE).
