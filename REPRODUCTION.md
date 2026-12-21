# Reproduction notes

The commands below use the versions pinned by each public project. Run them from the repository root after installing Git and Elan.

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

Each project paper directory contains its source, bibliography and published PDF. A standard AMS LaTeX installation can rebuild the Cohn, Valtr and Kronecker manuscripts with the usual `pdflatex`, BibTeX and `pdflatex` sequence. The current PDFs are supplied for reading. Journal-specific production classes are intentionally not included because no target journal has been selected.
