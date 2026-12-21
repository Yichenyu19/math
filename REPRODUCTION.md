# Reproduction notes

[English](REPRODUCTION.md)　/　[简体中文](REPRODUCTION.zh.md)

Start each section in a fresh checkout at the repository root. Record `git rev-parse HEAD` and use that same revision when comparing logs. Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.11 or newer (tested with 3.12.14). On Windows substitute the path to a working Python interpreter for `python3`. Each project selects its own Lean release.

## Bateman–Horn over finite fields

[Separate build targets](finite-field-prime-values/verification/reproducibility.md) use Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Use `+VerifyBH:olean` for the quadratic results. The short `CP20.lean` check covers four auxiliary statements in the broader draft. The two targets have different mathematical scope.

## Cohn and Valtr

Both projects pin Lean 4.24.0 and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` in their `formalization/lean-toolchain` and `lake-manifest.json` files.

```sh
cd Cohn/formalization
lean --version
lake exe cache get
lake env python3 replay.py

cd ../../Valtr/formalization
lean --version
lake exe cache get
lake env python3 replay.py
```

The cache step can fetch substantial upstream data. If the ProofWidgets release download fails, run `lake build proofwidgets:release` in the affected directory and retry the cache command. For a smaller cache request, pass the imported Mathlib module names to `lake exe cache get`.

Each replay script makes a fresh temporary build directory, compiles the local files with `--trust=0`, audits the declared endpoints and runs `Lean.Environment.replay`. It rejects errors, panic output and `sorryAx`. The current transcripts are in each project's `verification/replay-current.txt`. They are local checks, not hosted CI or external peer review.

## Kronecker

Kronecker pins Lean 4.24.0 and imports only `Std`. It also requires Node.js 24.15.0 or a compatible current Node.js release for the exact programs.

```sh
cd Kronecker/formalization
lean --version
lake env python3 replay.py
cd ../computation
node verify.mjs
node jacobi-trudi.mjs
```

Both programs independently recompute the seven coefficients and compare their records with `certificate.json`.

## Latin tableaux

LTC pins Lean 4.34.1 in `LTC/lean/lean-toolchain` and uses only Lean's bundled libraries for the two checked files.

```sh
cd LTC/lean
lean --version
lean -DwarningAsError=true R04_Conjecture61.lean
lean -DwarningAsError=true R28_QuantitativeGlobal.lean
cd ../..
python LTC/scripts/R02_verify_padding.py
python LTC/scripts/verify_62.py
```

The finite Conjecture 6.1 check uses a list model. Its full correspondence to the original relational definition remains outside the formalization.

## Weighted linear sieve

Greaves pins Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its replay uses Bash, Python 3 and GNU coreutils. See [`Greaves/formalization/README.md`](Greaves/formalization/README.md) for the frozen source checksums and the `build.sh --cache` command. The public GitHub Actions run is linked from the project README.

## Manuscripts

For Cohn, Valtr and Kronecker, copy the corresponding `paper/main.tex` and `paper/main.bib` into an empty directory. The rebuild used MiKTeX 25.12, pdfTeX 1.40.28, LaTeX2e 2026-06-01, MiKTeX-BibTeX 4.2, AMS-LaTeX, Latin Modern, booktabs, microtype and hyperref.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

Compare `main.pdf` with the named PDF in each project, and `main.bbl` with the supplied bibliography. Metadata and timestamps can change the binary digest of a rebuild.

The [single-quadratic](finite-field-prime-values/paper/inseparable-quadratics.tex), [general finite-field](finite-field-prime-values/paper/CP20-paper.tex) and [Latin tableaux](LTC/paper/latin_tableaux.tex) sources contain their bibliographies. In separate empty directories run the same pdfLaTeX command three times with the appropriate filename and omit BibTeX.

The [Greaves build records](Greaves/evidence/manuscript-build/README.md) use TeX Live 2025/dev (Debian), LaTeX2e 2024-11-01 patch 2, pdfTeX 1.40.26 for English and XeTeX 0.999996 for [Chinese](Greaves/paper-zh/BUILD.md).

## Integrity

With GNU coreutils run `sha256sum -c PUBLIC_SHA256SUMS.txt` at the repository root. The [release manifest](PUBLIC_SHA256SUMS.txt) hashes tracked content except itself. For a portable check against the committed Git objects run the following from the repository root with Python 3.11 or later.

```sh
python3 check_release.py
```

The check reads Git objects at HEAD. It also compares the current working files to the manifest and reports differences, including line-ending changes. Use an unmodified checkout with the repository’s line-ending rules. [Acceptance report](PUBLIC_RELEASE_REPORT.md).
