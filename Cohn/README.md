# A nonzero kernel element for Cohn's Lie algebra in every prime characteristic

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)
School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint candidate · 20 December 2026 · [PDF](paper/Cohn.pdf) · [LaTeX](paper/main.tex) · [BibTeX](paper/main.bib) · [Verification](verification/README.md) · [All projects](../README.md)

## Result

Let p be prime and k a field of characteristic p. Work over K=k[y_1,y_2,y_3]/(y_1^p,y_2^p,y_3^p). Cohn's three-generator Lie algebra has the relation y_3x_3=y_2x_2+y_1x_1. The manuscript exhibits a Jacobson–Zassenhaus element that survives in the Lie algebra but vanishes under every homomorphism to an associative K-algebra with its commutator bracket. In particular, the canonical map to the universal enveloping algebra has a nonzero kernel.

**Attribution and priority.** The example is due to [P. M. Cohn (1963)](https://doi.org/10.1112/jlms/s1-38.1.197). The formulation follows [Bokut, Chen and Chen (2011)](https://doi.org/10.1016/j.jalgebra.2011.04.020), Conjecture 4.3. Their Theorem 4.4 covers non-speciality for p=2,3,5. This preprint presents an argument for all primes. It makes no claim to the construction or to first priority for the proof.

## Proof and verification scope

| Part | Public endpoint | Evidence boundary |
| --- | --- | --- |
| Nonvanishing, vanishing in every associative image, failure of injectivity | CohnMain.lean, Cohn.nonzero, Cohn.all_maps_kill, Cohn.conjecture | Local Lean compilation and Lean.Environment.replay for the listed modules. |
| Universal property and the bracket-preserving linear-map formulation | CohnInterface.lean, Cohn.presentation_universal, Cohn.raw_no_embedding | Local Lean endpoint audit. |
| Kernel dimension at least 3p-5 and the shorter non-speciality argument | Paper | Paper proof. It is not claimed as a separately formalized Lean theorem. |

The current local replay reports 8 modules, 138 safe declarations and 93 theorems. No local axiom is introduced. The audited endpoints use only propext, Classical.choice and Quot.sound. This is a local replay, not a GitHub Actions run or a peer-review decision.

## Reproduce

From the repository root, with Git, Elan and Python 3.11 or later, run

    cd Cohn/formalization
    lean --version
    lake exe cache get
    lake env python3 replay.py

The toolchain, Lake file, dependency manifest and replay script are pinned. The recorded files in verification/ are historical local records for the source snapshot. They are not remote CI records.

## Citation and status

Cite Zhen Wang, A nonzero kernel element for Cohn's Lie algebra in every prime characteristic, preprint, 20 December 2026. Use CITATION.cff or the collection CITATION.bib. For code, include the Cohn/ directory and the exact Git commit. No peer review or priority determination is claimed. Licensing of original material is pending.

## AI use

OpenAI Codex (GPT-6) assisted with the argument from an initial outline, Lean development and checking, drafting and revision. The author is responsible for the mathematical content.
