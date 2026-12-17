# Proof concordance / 证明对照
The English and Chinese papers have the same theorem, proposition, lemma and equation numbers. They share the logical proof with Draft D; the R37 proof now precedes the continuous packet-law proof. The exact R36 construction follows in Appendices A–D; R36 and R37 denote construction families and do not number the manuscript's theorems.

Use the TeX label or chapter filename to consult the original Draft D maps here. Those maps retain Draft D section numbers and now link directly to the frozen Lean files; the editable repository's corresponding source directory is formalization/src/. The two extracted statements and their proof location are stable: p:law is in packet-law.tex and proved in r36-upper.tex through r36-downstream.tex; lem:dyadic-primes is extracted from the prime-reservoir paragraph of r36-rounding.tex into dyadic-primes.tex.

| Current claim | Source identifier | Lean endpoint |
|---|---|---|
| Theorem 1: all-moduli R37 | thm:main | [GreavesMertens.r37_all_moduli](../../formalization/src/GreavesMainTheorem.lean#L34) |
| Corollary 2: Greaves, real cardinality parameter | cor:zero | [GreavesMertens.all_real_counterfamily](../../formalization/src/GreavesBothTheorems.lean#L33) |
| Corollary 2: general weighted remainder | cor:zero | [GreavesGeneral.fixed_general_counterfamily](../../formalization/src/GreavesGeneralBridge.lean#L60) |
| Theorem 3: exact finite-level R36 | t:main | [GreavesMertens.r36_exact_floor_counterfamily](../../formalization/src/GreavesR36Exact.lean#L35) |
| Common packet law | p:law | [GreavesMertens.r36_general_finite_law](../../formalization/src/GreavesMainTheorem.lean#L24) |
| Positive-kernel obstruction | p:upper | [GreavesQuadratic.verified_relaxed_upper_obstruction](../../formalization/src/GreavesVerifiedTailRules.lean#L46) |

中、英文稿的定理、命题、引理和公式编号一致。R37 全模数整数构造移到正核与素数包定律的证明前；R36 有限水平构造放在附录 A–D。按 TeX 标签或章节文件名查阅旧对照表，不要按旧版章节序号定位。形式化命题的验证不等于对每句排版论文文字作验证。
