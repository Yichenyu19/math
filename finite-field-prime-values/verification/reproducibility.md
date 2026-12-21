# Reproducing the finite-field checks

[Project](../README.md) · [Status of the paper](../paper/STATUS.md) · [Recorded Windows limitation](windows-replay.md)

## Characteristic-two results

For the [quadratic preprint](../paper/inseparable-quadratics.pdf) and the explicit pair, use the dedicated target with Git, Elan and network access to the pinned dependencies. Start at the repository root.

```sh
cd finite-field-prime-values/formalization
lean --version
lake exe cache get
lake build +VerifyBH:olean
lake env lean --trust=0 VerifyBH.lean
lake env leanchecker --fresh --verbose VerifyBH
```

The first build compiles the imports of [VerifyBH.lean](../formalization/VerifyBH.lean). The next command prints the hypotheses and axiom dependencies. The last command performs a separate kernel replay from an empty environment and can require substantial memory. Compare with the [verification record](characteristic-two.md). A bare `lake build` selects the older CP20 target.

## Four auxiliary results in the general draft

The separate [entry point](../formalization/CP20.lean) uses only Std. In a fresh checkout with Elan installed, run from the repository root

```sh
cd finite-field-prime-values/formalization
lean --version
lean --trust=0 CP20.lean
```

The pinned version is Lean 4.34.1. Expect axiom reports for `CP20.cancel`, `CP20.classSum`, `CP20.predictedPos` and `CP20.tripleExcluded`. The last takes a product identity as a hypothesis. [The hosted check](https://github.com/Yichenyu19/math/actions/runs/50644927995) ran `lake env lean CP20.lean` at the linked commit.

## Larger development

The [manifest](../formalization/lake-manifest.json) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the same directory, the full local build and axiom inspection use

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

These commands cover more modules than the short CI job. The general joint asymptotic remains open even if all listed auxiliary checks pass.

## Source integrity

From the repository root run `sha256sum -c finite-field-prime-values/verification/CP20-source-SHA256SUMS.txt` with GNU coreutils. This [manifest](CP20-source-SHA256SUMS.txt) covers public files in this directory tree, excluding itself. The original [Lean manifest](../formalization/SHA256SUMS) uses paths relative to `formalization/`.
