# Three preprint candidates

This branch adds three self-contained mathematical project directories to the public math index and clarifies the evidence boundary for the existing projects.

## Projects

- Cohn contains a preprint and Lean endpoints for Cohn's original prime-characteristic example. The repository attributes the construction to Cohn and makes no priority claim for the construction or proof.
- Valtr contains a preprint and Lean endpoints for the ordinary planar spread statement. The matching upper examples and arbitrary-parameter adjustment remain paper arguments.
- Kronecker contains a preprint, finite Lean arithmetic and two exact Node.js computations for shifted Kronecker coefficients. The representation-theoretic argument and the machine-checked scope are described separately.

## Evidence policy

The README distinguishes paper proofs, Lean kernel replay, finite arithmetic, exact computation and GitHub Actions. A local replay is reported as local replay. It is not described as hosted CI, peer review or a priority determination. The Kronecker Lean theorems take the displayed coefficient values as hypotheses and do not derive the coefficients.

## Reproduction

Each project has its own pinned toolchain and dependency manifest. The current Cohn and Valtr transcripts are in `verification/replay-current.txt`. Kronecker's exact checks are in `computation/verify.mjs` and `computation/jacobi-trudi.mjs`. The root `REPRODUCTION.md` records the Lean, Mathlib, Python, Node.js and LaTeX requirements.

## Manuscripts and licensing

The paper directory in each project contains the PDF, LaTeX source, BibTeX file and generated bibliography. The manuscripts identify the author as Zhen Wang, School of Mathematics, China University of Mining and Technology, Xuzhou, China. AI assistance is disclosed in each manuscript. No repository-wide license has been selected for original material in this repository. The Greaves third-party notice applies only to the attributed portions described there.
