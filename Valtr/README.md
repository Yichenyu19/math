# Convex position in planar point sets with bounded spread

[English](README.md)　/　[简体中文](README.zh.md)

[English](README.md)　/　[简体中文](README.zh.md)

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)

School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint candidate · 20 December 2026 · [PDF](paper/Valtr.pdf) · [TeX](paper/main.tex) · [Cited works](paper/main.bib) · [Bibliography](paper/main.bbl) · [All projects](../README.md)

## Result

For $n\ge 2$ distinct points in the Euclidean plane, let $D$ be the largest distance divided by the smallest distance between distinct points. The paper finds a subset $S$ in convex position satisfying

$$
|S|\ge\frac{(n/D)^{2/3}}{1\,310\,720}.
$$

Each selected point lies outside the convex hull of the other selected points. The theorem needs no general-position assumption.

## Proof and verification

- [PlanarCheck.lean](formalization/PlanarCheck.lean) defines the distance ratio explicitly. `PlanarCheck.exposed_subset` states the displayed bound.
- `PlanarCheck.exponent` gives the lower bound $n^{2(1-\gamma)/3}/(1{,}310{,}720 A^{2/3})$ when $A>0$ and $D\le A n^\gamma$. This implication requires no interval restriction on $\gamma$.
- For fixed $A>0$ and $1/2<\gamma<1$, the paper obtains the matching order using [Valtr’s upper examples](https://doi.org/10.1007/BF02187831) and an adjustment for arbitrary positive $A$. This part uses the literature and a paper proof. Sharpness concerns the exponent only.

中文摘要　只讨论普通平面距离比。Lean 覆盖两个下界。匹配的上界依赖 Valtr 的构造和文中对参数的调整。

## Reproduce

[Lean endpoint types](formalization/Verify.lean) · [Verification scope and logs](verification/README.md) · [Pinned dependencies](formalization/lake-manifest.json) · [Build the paper](../REPRODUCTION.md)

From the repository root, with Git, Elan, Python 3.11 or later, run

```sh
cd Valtr/formalization
lean --version
lake exe cache get
lake env python3 replay.py
```

The [toolchain](formalization/lean-toolchain) selects Lean 4.24.0. The [Lake configuration](formalization/lakefile.toml) pins Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

## Citation and status

Cite Zhen Wang, *Convex position in planar point sets with bounded spread*, preprint, 20 December 2026. Use [BibTeX](../CITATION.bib) (`Wang2026Valtr`) or [CITATION.cff](CITATION.cff). For software include `Valtr/` and the Git commit. No peer review or priority determination is claimed. Licensing of original material is pending.

**AI use.** AI tools including OpenAI Codex (GPT-6) assisted with the mathematics, Lean development and checking, drafting and revision. See the manuscript for the full disclosure.
