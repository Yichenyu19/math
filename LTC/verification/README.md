# Verification record

Local strict compilation on 2026-12-04: Lean 4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52), Windows x86_64. Both files exited 0 with no warnings or errors under `-DwarningAsError=true`. The logs are included. This is a local reproduction, not a claim of independent external replication.

Final theorem axiom dependencies:

- `LatinCounterexample.counts`: none.
- `LatinCounterexample.refutes_conjecture61`: `propext`.
- `Latin62.conjecture62_original_type` and `Latin62.conjecture62_product_original_type`: `propext`, `Classical.choice`, `Quot.sound`.

No `sorry`, `admit`, `native_decide`, or custom axiom declarations were found. The quantitative file was cleaned of deprecated API and linter warnings without changing its theorem statements. Its 37 printed axiom-dependency lines agree with those of the preceding verified version.

## Manuscript and source integrity

The current six-page PDF adds the contact email and PDF title and author metadata. The mathematical text is unchanged. The [original manuscript and source](https://github.com/Yichenyu19/math/tree/fc2c949256472454a16286e0ad3f07478841d430/LTC/paper) remain available at the revision covered by the historical checksums below.

Current manuscript (SHA-256, paths from the repository root)

```text
813ed7d80fcb3250268f0db816d08f3e5e2819c46327cc27a04d9b5f040758e9  LTC/paper/latin_tableaux.tex
5a129fd97ee3378b497249651038bf803894fc5881f933ccd0324dabbefc3aa5  LTC/paper/latin_tableaux.pdf
```

## Original snapshot SHA-256

```text
16cec65c7581212ac9db1e281cc58c5a6f9d5033a4231fc3c69e2e72423f32f4  LTC/lean/R04_Conjecture61.lean
69166e2d755c566d79fe224bbc80bac21836739343ca085dbf7ab3dc9762935d  LTC/lean/R28_QuantitativeGlobal.lean
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  LTC/lean/lean-toolchain
617c45b98d25975ae82d090908f81a6925c36dd4b6a76736e8306d3eb5528f58  LTC/verification/R04_Conjecture61.strict.log
1b583b44dc28f7451a7e4a683af265e69465302dded699111dd5ed9529e2fe41  LTC/verification/R28_QuantitativeGlobal.strict.log
d78639f6620c2c828f57c0805034a98643bb159dcbab4ce112f448e427a4f71a  LTC/paper/latin_tableaux.tex
6253023730c30621fc87f8d0523e4915b1e9274e713562d0c59ec8dc67f2c9da  LTC/scripts/R02_verify_padding.py
2993a482a8e38a29b839e7de9ae9b1df02ee48523d9aca53b416a8847baa5e35  LTC/scripts/verify_62.py
288cd444d1f0fd96e0dc701bd46a664d1a2e9acad2fbac0f077997ff3f42a0d4  LTC/paper/latin_tableaux.pdf
```
