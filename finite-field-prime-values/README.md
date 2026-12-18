# Finite-field simultaneous prime values and joint parity obstructions

This directory contains the public research package for the finite-field project

> Simultaneous prime values and joint parity obstructions over finite fields

Internal source package identifier: CP20. The project studies simultaneous irreducibility of polynomial specializations in `F_q[T]`. In this setting, “prime value” means irreducible polynomial. The characteristic-two quadratic family gives a genuine joint parity obstruction that is invisible on every proper subtuple.

## Current status

The package contains a paper draft and a Lean 4.34.1 development. The R24 development formalizes many local algebraic, Möbius, parity, quadratic-family, and local analytic statements. In particular, the characteristic-two formula corresponding to the paper’s displayed equation (7), and the associated three-form exclusion result, have Lean endpoints.

The general asymptotic theorem stated in the paper is still open in this repository. The remaining gaps include the general periodicity lemma, classwise constancy of relation products, geometric and cohomological inputs, Lang descent, the general middle-range estimate, and the final joint Möbius-moment argument. This repository therefore does not claim a completed proof of the general finite-field Bateman–Horn-type theorem.

See [`docs/证明义务.zh.md`](docs/证明义务.zh.md) and [`docs/README.zh.md`](docs/README.zh.md) for the detailed boundary.

## Layout

- [`paper/`](paper/) contains the manuscript source and PDF.
- [`formalization/`](formalization/) contains the Lean project and source modules.
- [`verification/`](verification/) contains the recorded baseline logs and source hashes.
- [`docs/`](docs/) contains the proof map, open obligations, and the equation (7) route.

## Reproduce the current Lean endpoints

The project uses Lean toolchain `leanprover/lean4:v4.34.1`.

From `finite-field-prime-values/formalization` run:

```powershell
lean --version
lake build
lake env lean CP20.lean
lake env lean Audit.lean
```

A successful `CP20.lean` run reports the four original endpoints `CP20.cancel`, `CP20.classSum`, `CP20.predictedPos`, and `CP20.tripleExcluded`. These are auxiliary results and do not constitute the paper’s general main theorem.

The committed baseline logs were produced in the source package’s clean Lean environment. A fresh environment may need to download the locked Lake dependencies before building.

## Verification policy

- No `sorry`, `admit`, or undisclosed custom axioms are accepted.
- Every promoted result must state its full hypotheses.
- Local compilation, formalization of a lemma, and independent mathematical review are reported separately.
- The main repository index lists only results that meet its existing verification policy. CP20 is intentionally not listed there as a completed main result.

## Author

Zhen Wang  \
China University of Mining and Technology  \
w1957474816@gmail.com