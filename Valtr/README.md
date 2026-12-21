# Convex position in planar point sets with bounded spread

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)
School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint candidate · 20 December 2026 · [PDF](paper/Valtr.pdf) · [LaTeX](paper/main.tex) · [BibTeX](paper/main.bib) · [Verification](verification/README.md) · [All projects](../README.md)

## Result

For n >= 2 distinct points in the Euclidean plane, let D be the largest pairwise distance divided by the smallest distance between distinct points. The paper proves that some subset S in convex position satisfies (n/D)^(2/3) / 1,310,720. No general-position assumption is needed. Points outside S are unrestricted.

## Proof and verification scope

| Part | Public endpoint | Evidence boundary |
| --- | --- | --- |
| Ordinary planar spread and the convex-hull condition | PlanarCheck.lean, PlanarCheck.exposed_subset | Lean local compilation and kernel replay. |
| If D <= A n^gamma with A > 0 | PlanarCheck.exponent | Lean checks the one-sided lower-bound implication. |
| Matching order for fixed A > 0 and 1/2 < gamma < 1 | Valtr's upper examples and the paper's adjustment for arbitrary A | Existing literature and paper proof. |

The current local replay reports 27 modules, 252 safe declarations and 195 theorems. No local axiom is introduced. The audited endpoints use only propext, Classical.choice and Quot.sound. The Lean theorem does not claim an optimal numerical constant. The matching upper bound is not a Lean theorem in this repository.

## Reproduce

From the repository root, with Git, Elan and Python 3.11 or later, run

    cd Valtr/formalization
    lean --version
    lake exe cache get
    lake env python3 replay.py

The toolchain, Lake file, dependency manifest and replay script are pinned. The recorded files in verification/ are local records, not remote CI records.

## Citation and status

Cite Zhen Wang, Convex position in planar point sets with bounded spread, preprint, 20 December 2026. Use CITATION.cff or the collection CITATION.bib. For code, include the Valtr/ directory and the exact Git commit. No peer review or priority determination is claimed. Licensing of original material is pending.

## AI use

AI tools including OpenAI Codex (GPT-6) assisted with the mathematics, Lean development and checking, drafting and revision. The author is responsible for the mathematical content.
