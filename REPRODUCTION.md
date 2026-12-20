# Reproduction notes

## Lean

The projects were checked with Lean 4.24.0.

Cohn and Valtr use the Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Their manifests pin the dependency revisions. Kronecker imports Std only.

From the project directory, run the project's replay.py from its formalization directory with the pinned toolchain. On Windows, python may be used in place of python3 when it resolves to Python 3.11 or newer.

The replay script makes a fresh temporary build directory, compiles the local files with --trust=0, audits the declared endpoints, and runs Lean.Environment.replay. It rejects errors, panic output, and sorryAx. The recorded outputs in each verification directory are local records for the source snapshot. They do not claim hosted CI or external peer review.

## Kronecker exact computations

Run node verify.mjs and node jacobi-trudi.mjs from Kronecker/computation. The two programs independently recompute the seven coefficients and compare their records with certificate.json.

## Manuscript build

Each paper directory contains main.tex, main.bib, main.bbl, and the compiled PDF. A standard AMS LaTeX installation can rebuild a manuscript with the usual pdflatex, BibTeX, and pdflatex sequence. The current PDFs are supplied for reading. Journal-specific production classes are intentionally not included because no target journal has been selected.
