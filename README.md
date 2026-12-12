# Mathematics — Zhen Wang

A curated index of mathematical results with explicit Lean 4 proof endpoints and recorded verification.

## Lean-verified main results

| Result | Formal proof | Verification |
| --- | --- | --- |
| **Vizing average degree conjecture, maximum degree 7:** every finite simple connected 7-critical graph satisfies $\\lvert E(G)\\rvert \\ge 3\\lvert V(G)\\rvert+2$. | [Certified endpoint](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/blob/main/Main7A2/Lean1R143FinalCertified.lean) | [Independent GitHub Actions replay](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/runs/47845982944) |
| **Latin tableaux, Conjecture 6.2:** monotonicity under both full-column extensions, with quantitative multiplicative lower bounds. | [Lean proof: original-type endpoints](LTC/lean/R28_QuantitativeGlobal.lean) | [Local strict compilation record](LTC/verification/README.md) |

## Read the papers

- [Vizing average degree conjecture for maximum degree 7 — R208 preprint](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/blob/main/paper/MAIN7_R208_preprint.pdf). The [dedicated repository](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7) retains its frozen proof layout and verification history.
- [Two Monotonicity Conjectures for Latin Tableaux](LTC/paper/latin_tableaux.pdf) — [project overview and exact verification scope](LTC/README.md). This manuscript also includes a Lean-checked finite counterexample in a list model for Conjecture 6.1 and additional results not fully formalized. Those are not listed above as fully formalized original-type results.

## Inclusion and verification policy

- The main-results index lists only results with an explicit Lean theorem and recorded successful verification, without unresolved mathematical assumptions beyond the stated theorem hypotheses.
- Model-specific checks, incomplete formalizations and analytical extensions are distinguished from fully formalized results. They may be retained as supporting material, but are not promoted to the main-results index.
- Verification records distinguish local compilation from independent replay and disclose axiom dependencies and limitations. Formal verification is not a claim of external peer review or priority.

The only research directory hosted here is [LTC/](LTC/), containing the manuscript, Lean sources, scripts and verification records. MAIN7 is linked rather than copied or moved, preserving its existing paths, frozen source hashes and CI evidence.
