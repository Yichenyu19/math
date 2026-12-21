# Verification of the characteristic-two results

[Mathematical statements](../README.md) · [Reproduction](reproducibility.md) · [Lean entry point](../formalization/VerifyBH.lean) · [Printed types and axioms](VerifyBH.txt)

## What to inspect

| Result | File and principal declarations |
| --- | --- |
| Character sum input | [WeilKloosterman.lean](../formalization/BHQ4/WeilKloosterman.lean) proves `BHQ4.weilKloostermanAll_holds`. |
| Theorem 1.1, including the binary field | [Unconditional.lean](../formalization/BHQ4/Unconditional.lean) gives the asymptotic, its specialization and eventual existence for $F^2+T$. |
| Theorem 10.1 | [GeneralUnconditional.lean](../formalization/BHQ4/GeneralUnconditional.lean) gives the count for $AF^2+B$ in two equivalent formulations and proves eventual existence. The field, coefficients and nonzero leading coefficient are fixed before the error constant is chosen. |
| Explicit binary pair | [HQF2ZeroWeilPairs.lean](../formalization/BHFF/HQF2ZeroWeilPairs.lean) proves existence, the lower bound and infinitude. The input degree is $2^{a-1}-2$ for odd $a\ge3$. The value degree is $2^a-1$. |

## Local checks

Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, with the nine upstream revisions in the [Lake manifest](../formalization/lake-manifest.json). The [source digests](../formalization/SHA256SUMS) include the verification entry point.

The first local build used an empty project output directory, the pinned upstream artifacts and `lean --trust=0` for each of the 47 imported project modules and the entry point. The imports comprise 23 CP20 modules, 23 BHQ4 modules and one BHFF module. The 21 warnings across three modules concern unused arguments, section variables or style. All ten requested axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

A second local build used the Lake target `+VerifyBH:olean` and completed 2,744 jobs including dependencies. Lake read local checkouts of the same nine upstream revisions. The command `lake env lean --trust=0 VerifyBH.lean` produced the same types and axiom reports as the first compilation. The [transcript](VerifyBH.txt) is that output with LF line endings. The [manuscript](../paper/inseparable-quadratics.pdf) maps 50 identifiers to their source modules in Table 1. This map includes intermediate lemmas with assumptions.

## Limits

The [general draft](../paper/CP20-paper.pdf) has a separate [status page](../paper/STATUS.md). The CP20 workflow verifies source digests and runs [CP20.lean](../formalization/CP20.lean). It does not build the new `VerifyBH` target. The older local CP20 logs in this directory concern the earlier development. Neither the paper’s full exposition nor historical priority is certified by these checks.
