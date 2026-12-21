# Mathematics · Zhen Wang (王震)

School of Mathematics, China University of Mining and Technology, Xuzhou, China

[w1957474816@gmail.com](mailto:w1957474816@gmail.com) · [Reproduce the checks](REPRODUCTION.md) · [Cite a paper](CITATION.bib) · [Verification report](RELEASE_NOTES.md)

I study problems in combinatorics, algebra, discrete geometry and number theory. This index pairs each manuscript with the exact statements checked in Lean and the computations used in the proof. Five projects live here. The Vizing proof has a [dedicated repository](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7).

## Three preprint candidates

| Project and paper | Mathematical claim | What was checked locally |
| --- | --- | --- |
| [Cohn](Cohn/README.md) · [PDF](Cohn/paper/Cohn.pdf) | In Cohn’s three-generator Lie algebra, a nonzero element maps to zero in the enveloping algebra for every prime characteristic. | [Lean kernel replay](Cohn/verification/README.md) covers the obstruction and non-embedding. The kernel dimension bound is a paper argument. |
| [Planar spread](Valtr/README.md) · [PDF](Valtr/paper/Valtr.pdf) | Among $n$ distinct planar points of spread $D$, at least $(n/D)^{2/3}/1{,}310{,}720$ are in convex position. | [Lean kernel replay](Valtr/verification/README.md) covers the lower bounds. The matching upper bound uses Valtr’s examples and a paper argument. |
| [Shifted Kronecker coefficients](Kronecker/README.md) · [PDF](Kronecker/paper/Kronecker.pdf) | Two counterexamples to the generalized unimodality conjecture of Amanov and Yeliussizov. | [Finite Lean checks and two integer programs](Kronecker/verification/README.md). The representation theory is proved on paper. |

## Other preprints and formal proofs

| Project and paper | Mathematical claim | Evidence and limits |
| --- | --- | --- |
| [Vizing, maximum degree 7](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7) · [R208 PDF](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/blob/439fa2fcbef971837f28a14ec2d9837f8c205801/paper/MAIN7_R208_preprint.pdf) | Every finite simple connected 7-edge-critical graph has at least $3n+2$ edges. | [R162 theorem](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/blob/8660a31d52ecf92c244337e878777f5004c37004/Main7A2/Lean1R143FinalCertified.lean) · [GitHub Actions](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/runs/47845982944). Only maximum degree seven. |
| [Latin tableaux](LTC/README.md) · [PDF](LTC/paper/latin_tableaux.pdf) | Both full-column extensions in Conjecture 6.2 preserve monotonicity, with quantitative bounds. | [Local strict Lean compilation](LTC/verification/README.md) for 6.2. The 88 versus 64 counterexample to 6.1 is checked in a list model. Its full correspondence with the original definition remains unformalized. |
| [Weighted linear sieve](Greaves/README.md) · [PDF](Greaves/paper/main.pdf) · [中文](Greaves/paper-zh/main.pdf) | For sufficiently large fixed $R$, all-moduli counterexamples to the zero-defect prediction and a separate exact finite-level construction. | [Lean statements](Greaves/formalization/Verify.lean) · [Theorem map](Greaves/evidence/manuscript-concordance/README.md) · [GitHub Actions](https://github.com/Yichenyu19/math/actions/runs/49970810442). No claim for a prescribed small $R$. |

## Reading and citing the evidence

Start with the project link for hypotheses, proof scope and commands. A Lean check applies to the named declarations. A computation checks the specified finite inputs. An Actions run identifies the commit it built. None of these establishes peer review, publication or priority. The manuscripts describe the AI assistance used in each project.

For a mathematical result, use the matching [preprint entry](CITATION.bib). For code, include the project directory and exact Git commit. [CITATION.cff](CITATION.cff) identifies the collection. The Vizing repository records its own frozen software citation.

**Licensing is pending** for original material in this repository. No repository-wide license has been selected. The [Greaves third-party notice](Greaves/formalization/third-party/NOTICES.md) applies to the attributed portions only. The [Vizing notice](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/blob/main/NOTICE) defines the scope of its separate software license.
