# Offline manuscript builds / 论文离线构建

- English source: paper/main.tex, AMS article with pdfLaTeX.
- 中文源文件：paper-zh/main.tex，AMS 论文样式，使用 XeLaTeX、Noto Serif CJK SC、Noto Sans CJK SC 与 DejaVu Sans Mono。数学符号仍采用 AMS/Computer Modern。
- Both directories include the standalone primary source and all TeX inputs. Bibliography is embedded; no BibTeX downloads are needed.

From the [Greaves project directory](../../README.md), run each build in its language directory with configured system formats.

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
cd ../paper-zh
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

The English [third-pass transcript](en/pass-3.stdout.log) retains the output with one temporary font-map path replaced by a marker. The [four manuscript hashes](manuscripts.sha256) apply to the supplied TeX and PDFs.

The optional rebuild-offline.sh in each directory bootstraps an isolated format and runs three passes. It requires a TeX Live distribution, Poppler, standard Linux command-line tools, and, for Chinese, the named system fonts plus Latin Modern. The script takes SOURCE_DIR MAIN_TEX OUTPUT_DIR; use a new output directory outside the source tree. No network fetches, system TeX changes, external compilation or shell escape are used. Receipt digests identify the PDFs supplied here; a different toolchain or build timestamp may change PDF bytes.

This directory records the delivered builds. To re-run the visual and label audit, use the build directories as the first two arguments: python3 evidence/manuscript-build/audit-pdf.py EN_BUILD ZH_BUILD AUDIT_OUTPUT. Python needs PyMuPDF and Pillow. The builds must each include main.pdf, main.aux, and logs from the offline scripts.
