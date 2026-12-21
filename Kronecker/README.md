# Interior dips in shifted Kronecker coefficients

**Zhen Wang (王震)** · [w1957474816@gmail.com](mailto:w1957474816@gmail.com)
School of Mathematics, China University of Mining and Technology, Xuzhou, China

Preprint candidate · 20 December 2026 · [PDF](paper/Kronecker.pdf) · [LaTeX](paper/main.tex) · [BibTeX](paper/main.bib) · [Verification](verification/README.md) · [All projects](../README.md)

## Result

Amanov and Yeliussizov's Conjecture 1.2 predicts unimodality when a full row of even width is added to each of three partitions. The preprint gives two counterexamples. The separate conjecture about identical rectangles, their Conjecture 1.1, is outside the claim.

| Width | Evidence of a dip | How the values are obtained |
| --- | --- | --- |
| Six | (g_0,g_2,g_9)=(1,0,1) at three nonconsecutive indices | The paper reduces the decisive coefficient to a character sum in S6. |
| Four | (g_0,...,g_6)=(1,2,6,5,6,2,1) | Two exact programs compute all seven values. The middle three are 6,5,6. |

## Proof and verification scope

- Paper proof. The representation-theoretic identification, exterior-power decomposition and extension to widths twice an odd integer greater than one remain manuscript arguments.
- Lean finite check. SmallCheck.lean checks the eleven cycle types, class arithmetic and the implication from each stated dip to nonunimodality. KroneckerCheck.width_four and KroneckerCheck.width_six take the displayed values as hypotheses. Lean does not derive the seven Kronecker coefficients.
- Exact computation. verify.mjs and jacobi-trudi.mjs use different character calculations. Both check certificate.json, including trace digests over 144,759 conjugacy classes.

The Lean replay reports one local module, 34 safe declarations and 20 theorems. The arithmetic declarations have no axioms. The two implication theorems use propext and Quot.sound. The replay and exact computations are local checks, not hosted CI or peer review.

## Reproduce

From the repository root, with Git, Elan, Python 3.11 or later and Node.js 24.15.0, run

    cd Kronecker/formalization
    lean --version
    lake env python3 replay.py
    cd ../computation
    node verify.mjs
    node jacobi-trudi.mjs

The toolchain, Lake file, replay script and verification records are included. The scripts use Node.js built-ins only.

## Citation and status

Cite Zhen Wang, Interior dips in shifted Kronecker coefficients, preprint, 20 December 2026. Use CITATION.cff or the collection CITATION.bib. For code, include the Kronecker/ directory and the exact Git commit. No peer review or priority determination is claimed. Licensing of original material is pending.

## AI use

AI tools including OpenAI Codex (GPT-6) assisted with the argument, character computations and tests, limited Lean checks, drafting and revision. The author is responsible for the mathematical content.
