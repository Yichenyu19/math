# Interior dips in shifted Kronecker coefficients

[English](README.md)　/　[简体中文](README.zh.md)

[English](README.md)　/　[简体中文](README.zh.md)

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)

School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint candidate · 20 December 2026 · [PDF](paper/Kronecker.pdf) · [TeX](paper/main.tex) · [Cited works](paper/main.bib) · [Bibliography](paper/main.bbl) · [All projects](../README.md)

## Result

The paper gives two counterexamples to the three-factor case of Amanov and Yeliussizov’s generalized unimodality conjecture. Adding a full row of even width to each partition produces the sequence under study. The numbering follows [the authors’ first version](https://arxiv.org/abs/2312.17054v1). The examples concern Conjecture 1.2 and leave Conjecture 1.1 on identical rectangles untouched.

| Width | Values | Source of the values |
| --- | --- | --- |
| Six | $(g_0,g_2,g_9)=(1,0,1)$ at nonconsecutive indices | A decomposition on paper reduces the decisive coefficient to a character sum for $S_6$. |
| Four | $(g_0,\ldots,g_6)=(1,2,6,5,6,2,1)$ | Both exact programs compute all seven values. The middle three form a strict dip. |

## Proof and verification

- **Paper.** The exterior-power argument, identification of the coefficients and extension to widths twice an odd integer greater than one are manuscript arguments.
- **Lean.** [SmallCheck.lean](formalization/SmallCheck.lean) checks arithmetic for eleven cycle types. `KroneckerCheck.width_four` and `KroneckerCheck.width_six` each assume three values of a sequence and deduce failure of unimodality. Lean does not derive the Kronecker coefficients.
- **Exact programs.** [Rim-hook recursion](computation/verify.mjs) and [Jacobi–Trudi determinants](computation/jacobi-trudi.mjs) compute characters by different methods. Both compare with the same [certificate](computation/certificate.json), including class-by-class trace digests.

中文摘要　宽六的三个下标为 0、2、9。宽四的七项由两套程序重算。Lean 核对有限算术与给定数值后的非单峰推论，表示论归约是纸面证明。

## Reproduce

[Lean endpoint types](formalization/Verify.lean) · [Verification scope and logs](verification/README.md) · [Pinned dependencies](formalization/lake-manifest.json) · [Build the paper](../REPRODUCTION.md)

From the repository root, with Git, Elan, Python 3.11 or later and Node.js 24.15.0, run

```sh
cd Kronecker/formalization
lean --version
lake env python3 replay.py
cd ../computation
node verify.mjs
node jacobi-trudi.mjs
```

The [toolchain](formalization/lean-toolchain) selects Lean 4.24.0. The proof file uses Std, and the programs use only Node built-ins.

## Citation and status

Cite Zhen Wang, *Interior dips in shifted Kronecker coefficients*, preprint, 20 December 2026. Use [BibTeX](../CITATION.bib) (`Wang2026Kronecker`) or [CITATION.cff](CITATION.cff). For software include `Kronecker/` and the Git commit. No peer review or priority determination is claimed. Licensing of original material is pending.

**AI use.** AI tools including OpenAI Codex (GPT-6) assisted with the arguments, character computations and tests, limited Lean checks, drafting and revision. See the manuscript for the full disclosure.
