# Verification record

Local strict compilation on 2026-12-04: Lean 4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52), Windows x86_64. Both files exited 0 with no warnings or errors under `-DwarningAsError=true`. The logs are included. This is a local reproduction, not a claim of independent external replication.

Final theorem axiom dependencies:

- `LatinCounterexample.counts`: none.
- `LatinCounterexample.refutes_conjecture61`: `propext`.
- `Latin62.conjecture62_original_type` and `Latin62.conjecture62_product_original_type`: `propext`, `Classical.choice`, `Quot.sound`.

No `sorry`, `admit`, `native_decide`, or custom axiom declarations were found. The quantitative file was cleaned of deprecated API and linter warnings without changing its theorem statements. Its 37 printed axiom-dependency lines agree with those of the preceding verified version.

## SHA-256

```text
16cec65c7581212ac9db1e281cc58c5a6f9d5033a4231fc3c69e2e72423f32f4  LTC/lean/R04_Conjecture61.lean
69166e2d755c566d79fe224bbc80bac21836739343ca085dbf7ab3dc9762935d  LTC/lean/R28_QuantitativeGlobal.lean
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  LTC/lean/lean-toolchain
617c45b98d25975ae82d090908f81a6925c36dd4b6a76736e8306d3eb5528f58  LTC/verification/R04_Conjecture61.strict.log
1b583b44dc28f7451a7e4a683af265e69465302dded699111dd5ed9529e2fe41  LTC/verification/R28_QuantitativeGlobal.strict.log
0179107b94e41b2dbbe6f7ba63a26a2310869adb89ad2686fc3b492a60a160bb  LTC/paper/latin_tableaux.tex
6253023730c30621fc87f8d0523e4915b1e9274e713562d0c59ec8dc67f2c9da  LTC/scripts/R02_verify_padding.py
2993a482a8e38a29b839e7de9ae9b1df02ee48523d9aca53b416a8847baa5e35  LTC/scripts/verify_62.py
21ff60687667cf900648db60d2eb75d8f04dad478e9adaf3e6aca6b94e28f6c3  LTC/paper/latin_tableaux.pdf
```
