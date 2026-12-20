# Three preprint candidates

This branch adds three self-contained mathematical project directories to the public math index.

## Projects

- Cohn contains a preprint and Lean endpoints for the prime-characteristic Cohn example. The repository describes the result as a proof of Cohn's original example and does not claim priority for the underlying construction.
- Valtr contains a preprint and Lean endpoints for the ordinary planar spread statement.
- Kronecker contains a preprint, finite Lean arithmetic, and two exact Node.js computations for shifted Kronecker coefficients. The representation-theoretic argument and the machine-checked scope are described separately.

## Evidence policy

The README table lists only statements with explicit Lean endpoints and recorded local replay. The paper links include the full manuscript and the verification materials. Local kernel replay is reported as local replay. It is not described as GitHub Actions, peer review, or a priority determination.

The Kronecker paper is kept in the reading list because its main calculation combines paper mathematics and exact finite computation. It is not promoted to the Lean-verified main-results table.

## Reproduction

Each project has its own formalization/lean-toolchain, lakefile.toml, lake-manifest.json, Verify.lean, KernelReplay.lean, and replay.py. The pinned Lean version is 4.24.0. Cohn and Valtr pin Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Kronecker uses only Std.

Run the project's replay.py from its formalization directory with the pinned toolchain. Kronecker's exact checks are in computation/verify.mjs and computation/jacobi-trudi.mjs.

## Manuscripts

The paper directory in each project contains the PDF, LaTeX source, BibTeX file, and generated bibliography. The manuscripts identify the author as Zhen Wang, School of Mathematics, China University of Mining and Technology, Xuzhou, China. AI assistance is disclosed in each manuscript.
