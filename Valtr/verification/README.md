# Valtr verification record

[Project](../README.md) · [Reproduction](../../REPRODUCTION.md) · [Current transcript](replay-current.txt)

## Local Lean check

The [driver](../formalization/replay.py) compiled the project modules in an empty build directory with Lean 4.24.0 and `--trust=0`, checked [Verify.lean](../formalization/Verify.lean) and ran [Lean.Environment.replay](../formalization/KernelReplay.lean) on the safe declarations. Each group reported zero local axioms. This run reused upstream dependencies at the pinned revisions. The transcript records local execution, with no hosted CI or peer-review claim.

The driver compiles **29 modules** and replays them in two groups because of a name collision in compiler-generated declarations. The second group can import the already compiled first group.

| Group | Modules | Safe declarations | Theorems | Unsafe or partial entries skipped |
| --- | ---: | ---: | ---: | ---: |
| PhaseMass and Crossing | 2 | 115 | 51 | 4 |
| Remaining modules through PlanarCheck | 27 | 252 | 195 | 5 |

The six axiom reports show only `propext`, `Classical.choice` and `Quot.sound`. [The two explicit planar statements](../formalization/PlanarCheck.lean) give lower bounds. The matching upper bound uses published examples and the paper’s adjustment for arbitrary positive $A$.

## Provenance

The [current transcript](replay-current.txt) lists the SHA-256 digests of all 31 Lean inputs, including both verification files. [replay.txt](replay.txt) and [replay-local.txt](replay-local.txt) are identical historical copies from before line-ending normalization. Use the current transcript for byte comparisons.
