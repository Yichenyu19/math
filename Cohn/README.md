# A nonzero kernel element for Cohn's Lie algebra in every prime characteristic

[English](README.md)　/　[简体中文](README.zh.md)

[English](README.md)　/　[简体中文](README.zh.md)

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)

School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint candidate · 20 December 2026 · [PDF](paper/Cohn.pdf) · [TeX](paper/main.tex) · [Cited works](paper/main.bib) · [Bibliography](paper/main.bbl) · [All projects](../README.md)

## Result and attribution

Let $p$ be a prime and $k$ a field of characteristic $p$. Cohn’s three-generator Lie algebra is defined over the ring $K=k[y_1,y_2,y_3]/(y_1^p,y_2^p,y_3^p)$ by the relation $y_3x_3=y_2x_2+y_1x_1$. The manuscript exhibits a nonzero Jacobson–Zassenhaus element killed by every homomorphism to an associative $K$-algebra with its commutator bracket. In particular the canonical map into the universal enveloping algebra has a nonzero kernel.

The construction is due to [P. M. Cohn (1963)](https://doi.org/10.1112/jlms/s1-38.1.197), *A Remark on the Birkhoff-Witt Theorem* ([bibliographic record](https://api.crossref.org/works/10.1112/jlms/s1-38.1.197)). The formulation follows [Bokut, Chen and Chen (2011)](https://doi.org/10.1016/j.jalgebra.2011.04.020), Conjecture 4.3. Their Theorem 4.4 covers non-speciality for $p=2,3,5$. This preprint presents an argument for all primes. No claim of first priority is made.

## Proof and verification

- [CohnMain.lean](formalization/CohnMain.lean) proves `Cohn.nonzero`, `Cohn.all_maps_kill` and `Cohn.conjecture`. The latter includes failure of injectivity.
- [CohnInterface.lean](formalization/CohnInterface.lean) checks the universal property and excludes injective bracket-preserving linear maps.
- The lower bound $3p-5$ on the kernel dimension over $k$ and the shorter proof of non-speciality are paper arguments.

中文摘要　构造归于 Cohn。Lean 核对任意素特征下的非零核元和不可嵌入性，维数下界由论文另证。

## Reproduce

[Lean endpoint types](formalization/Verify.lean) · [Verification scope and logs](verification/README.md) · [Pinned dependencies](formalization/lake-manifest.json) · [Build the paper](../REPRODUCTION.md)

From the repository root, with Git, Elan, Python 3.11 or later, run

```sh
cd Cohn/formalization
lean --version
lake exe cache get
lake env python3 replay.py
```

The [toolchain](formalization/lean-toolchain) selects Lean 4.24.0. The [Lake configuration](formalization/lakefile.toml) pins Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

## Citation and status

Cite Zhen Wang, *A nonzero kernel element for Cohn's Lie algebra in every prime characteristic*, preprint, 20 December 2026. Use [BibTeX](../CITATION.bib) (`Wang2026Cohn`) or [CITATION.cff](CITATION.cff). For software include `Cohn/` and the Git commit. No peer review or priority determination is claimed. Licensing of original material is pending.

**AI use.** OpenAI Codex (GPT-6) assisted with the argument from a preliminary outline, Lean development and checking, drafting and revision. See the manuscript for the full disclosure.
