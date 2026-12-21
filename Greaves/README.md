# Divisor counts and the zero-defect conjecture for the weighted sieve

[English](README.md)　/　[简体中文](README.zh.md)

[English](README.md)　/　[简体中文](README.zh.md)

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)

School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint · 17 December 2026 · [中文导读](README.zh.md) · [BibTeX](../CITATION.bib) (`Wang2026Greaves`) · [All projects](../README.md)

For software, include the exact commit and `Greaves/formalization/`. The historical run linked below used [7fd9d59](https://github.com/Yichenyu19/math/tree/7fd9d59105dc650412c6a05a8a17adc8e297f369/Greaves/formalization).

[English PDF](paper/main.pdf) · [中文 PDF](paper-zh/main.pdf) · [Lean statements](formalization/Verify.lean) · [GitHub Actions replay](https://github.com/Yichenyu19/math/actions/runs/49970810442)

Can the counts of multiples of every integer force an almost prime? For sufficiently large fixed R, even a uniform absolute error in all these counts allows every element to have more than R distinct prime factors. The fixed saving in the size exponent puts the example strictly inside the range predicted in [Greaves (1985), pp. 143–146](https://doi.org/10.4064/-17-1-143-153).

| Result | Range | Counts |
| --- | --- | --- |
| Theorem 1 | Every positive modulus d | X/d with an absolute bounded error |
| Theorem 3 | Every d from 1 through D, with X = ⌈D(log D)⁵⁰⌉ | Exactly ⌊X/d⌋ |

The sets are different. Both are ordinary sets of distinct positive integers. Neither construction settles a prescribed small R, an optimal numerical defect or a question about the values of a particular polynomial.

G. Greaves, *A comparison of some weighted sieves* (1985) · [Bibliographic record](https://api.crossref.org/works/10.4064/-17-1-143-153)

## Reading the proof

- **§1** gives the implication for the weighted sieve, including the constant rescaling needed for the strict summed remainder bound.
- **§§2–8** construct the all-moduli set assuming Proposition 2.1. The simultaneous rounding in §6 controls large divisors across classes.
- **§§9–11** prove Proposition 2.1. The analytic obstruction appears in Proposition 9.1.
- **Appendices A–D** give the separate exact construction.

[Formalization guide](formalization/README.md) · [Theorem map](evidence/manuscript-concordance/README.md) · [Verification scope](evidence/README.md) · [English source](paper/main.tex) · [Chinese source](paper-zh/main.tex)

## Reproduce

**Manuscript.** From the repository root with AMS-LaTeX, microtype, mathtools and latexmk, run

```sh
cd Greaves/paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

For the Chinese edition, follow the local engine and font instructions in [the Chinese build notes](paper-zh/BUILD.md).

Open the LaTeX sources in VS Code with the optional, open-source [LaTeX Workshop](https://github.com/James-Yu/LaTeX-Workshop) extension for compilation, PDF preview and navigation. The editor is not required. The command-line builder is [latexmk](https://ctan.org/pkg/latexmk). No manuscript upload or hosted writing tool is required.

**Formal proofs.** Follow the pinned Lean/Mathlib setup in [formalization/README.md](formalization/README.md). Start with `GreavesMertens.r37_all_moduli`, `GreavesMertens.fixed_counterfamily`, and `GreavesMertens.greaves_zero_defect_negated` in `formalization/Verify.lean`. The source checksums are in `formalization/SHA256SUMS`. On Windows, use WSL or another environment with Bash and GNU coreutils for the replay.

## Provenance and scope

Generative AI contributed to mathematical proof development, Lean formalization, checking, and manuscript preparation. The manuscript describes this contribution. Lean verifies formal statements, not the prose, literature priority, or suitability for a specific journal. No external peer review or priority claim is implied. Upstream code notices are in [formalization/third-party](formalization/third-party/NOTICES.md); those notices do not license the entire project.
