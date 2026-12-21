# Cohn verification record

[Project](../README.md) · [Reproduction](../../REPRODUCTION.md) · [Current transcript](replay-current.txt)

## Local Lean check

The [driver](../formalization/replay.py) compiled the project modules in an empty build directory with Lean 4.24.0 and `--trust=0`, checked [Verify.lean](../formalization/Verify.lean) and ran [Lean.Environment.replay](../formalization/KernelReplay.lean) on the safe declarations. Each group reported zero local axioms. This run reused upstream dependencies at the pinned revisions. The transcript records local execution, with no hosted CI or peer-review claim.

The eight modules contain 138 safe declarations and 93 theorems. The checker skipped two unsafe or partial entries. All ten requested axiom reports show only `propext`, `Classical.choice` and `Quot.sound`.

The [obstruction](../formalization/CohnMain.lean) and [presentation](../formalization/CohnInterface.lean) are covered. The dimension corollary and the shorter argument remain paper proofs.

## Provenance

The [current transcript](replay-current.txt) lists the SHA-256 digests of all 10 Lean inputs, including both verification files. [replay.txt](replay.txt) and [replay-local.txt](replay-local.txt) are identical historical copies from before line-ending normalization. Use the current transcript for byte comparisons.
