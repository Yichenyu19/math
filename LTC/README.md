# Two Monotonicity Conjectures for Latin Tableaux

[English](README.md)　/　[简体中文](README.zh.md)

[English](README.md)　/　[简体中文](README.zh.md)

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)

School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint · 4 December 2026 · [BibTeX](../CITATION.bib) (`Wang2026LatinTableaux`) · [All projects](../README.md)

Cite the manuscript for the mathematical argument. For code, add the exact Git commit and `LTC/`. No peer review or priority is claimed.

## Lean-verified main result

Conjecture 6.2 (original-type monotonicity and quantitative bounds):

- `Latin62.conjecture62_original_type`
- `Latin62.conjecture62_product_original_type`

Both endpoints are in [R28_QuantitativeGlobal.lean](lean/R28_QuantitativeGlobal.lean). See the [strict compilation record](verification/README.md) for axioms and verification scope. This was a local verification, not an independent external replay.

## Supporting results and formalization limits

The finite Conjecture 6.1 counterexample has Lean-checked counts (88 and 64) and a refutation theorem in an executable list model, in [R04_Conjecture61.lean](lean/R04_Conjecture61.lean). The full correspondence to the original relational definition has not been formalized. The infinite family, equality classification and standalone arbitrary-palette counting theorem are not fully formalized. These results are retained as companion material rather than advertised as fully formalized original-type theorems.

## Manuscript and supplementary material

- [Manuscript (PDF)](paper/latin_tableaux.pdf)
- [LaTeX source](paper/latin_tableaux.tex)
- [Lean sources](lean/)
- [Computational scripts](scripts/)
- [Verification details](verification/README.md)

The manuscript addresses Conjectures 6.1 and 6.2 in Daugherty et al., *Counting and Constructing Latin Tableaux* ([arXiv:2610.29291](https://arxiv.org/abs/2610.29291)). It gives a finite counterexample to the first conjecture, extends it to an infinite family, and proves the second conjecture with multiplicative lower bounds.

## Reproduce the Lean checks

Install Lean via elan. The toolchain file pins Lean 4.34.1. From the repository root, run:

```sh
cd LTC/lean
lean --version
lean -DwarningAsError=true R04_Conjecture61.lean
lean -DwarningAsError=true R28_QuantitativeGlobal.lean
```

The two files use only Lean's bundled libraries (`Lean` and `Init` respectively); no mathlib dependency is required.

## Computational checks

With Python 3, from the repository root:

```sh
python LTC/scripts/R02_verify_padding.py
python LTC/scripts/verify_62.py
```

The first script verifies the finite counts and exact polynomial used in the infinite-family argument. The second tests reversible insertions on finite examples; these tests do not replace the general proof.

## Scope

The first Lean file verifies the finite refutation in an executable list representation. Its full correspondence to the original relational tableau definition is not formalized. The second verifies the original-type monotonicity and quantitative bounds for Conjecture 6.2. The infinite family, equality classification, and standalone arbitrary-palette counting theorem are not fully formalized. The manuscript's AI declaration describes the research and writing assistance.
