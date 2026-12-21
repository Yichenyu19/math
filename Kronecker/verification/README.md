# Kronecker verification record

[Project](../README.md) · [Reproduction](../../REPRODUCTION.md) · [Current transcript](replay-current.txt)

## Local Lean check

The [driver](../formalization/replay.py) compiled the project modules in an empty build directory with Lean 4.24.0 and `--trust=0`, checked [Verify.lean](../formalization/Verify.lean) and ran [Lean.Environment.replay](../formalization/KernelReplay.lean) on the safe declarations. Each group reported zero local axioms. The proof module imports Std. The transcript records local execution, with no hosted CI or peer-review claim.

[SmallCheck.lean](../formalization/SmallCheck.lean) contains 34 safe declarations and 20 theorems. The checker skipped three unsafe or partial entries. The six arithmetic reports list no axioms. The two implications use `propext` and `Quot.sound`. See the [endpoint excerpt](endpoint.txt) for their numerical hypotheses.

## Exact computations

Node.js 24.15.0 reproduced the width-four values **1, 2, 6, 5, 6, 2, 1**. The checks cover 144,759 conjugacy classes in seven degrees, 21 character norms, class masses, integer numerators and trace digests. Both programs recompute the data before comparing with [certificate.json](../computation/certificate.json).

| Implementation | Output matching the rerun | Identical earlier copies |
| --- | --- | --- |
| [Rim hooks](../computation/verify.mjs) | [Output](verify-branch.txt) | [Local](verify-local.txt) · [Initial](verify.txt) |
| [Jacobi–Trudi](../computation/jacobi-trudi.mjs) | [Output](jacobi-trudi-branch.txt) | [Local](jacobi-trudi-local.txt) · [Initial](jacobi-trudi.txt) |

These finite comparisons do not establish the representation-theoretic reduction in Lean.

## Provenance

The [current transcript](replay-current.txt) lists the SHA-256 digests of all 3 Lean inputs, including both verification files. [replay.txt](replay.txt) and [replay-local.txt](replay-local.txt) are identical historical copies from before line-ending normalization. Use the current transcript for byte comparisons.
