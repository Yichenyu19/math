# Mathematics — Zhen Wang

A curated index of mathematical results with explicit Lean 4 proof endpoints and recorded verification.

## Lean-verified main results

| Result | Formal proof | Verification |
| --- | --- | --- |
| **Vizing average degree conjecture, maximum degree 7:** every finite simple connected 7-critical graph satisfies **e(G) ≥ 3v(G) + 2**. | [Certified endpoint](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/blob/main/Main7A2/Lean1R143FinalCertified.lean) | [Independent GitHub Actions replay](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/runs/47845982944) |
| **Latin tableaux, Conjecture 6.2:** monotonicity under both full-column extensions, with quantitative multiplicative lower bounds. | [Lean proof: original-type endpoints](LTC/lean/R28_QuantitativeGlobal.lean) | [Local strict compilation record](LTC/verification/README.md) |
| **Weighted linear sieve, zero-defect conjecture:** all-moduli counterexamples for sufficiently large fixed R and a separate exact finite-level construction. | [Lean statements](Greaves/formalization/Verify.lean) · [Theorem map](Greaves/evidence/manuscript-concordance/README.md) | [GitHub Actions replay](https://github.com/Yichenyu19/math/actions/runs/49970810442) |
| **Cohn's three-generator Lie algebra, prime characteristic:** the displayed Jacobson obstruction is nonzero in the Lie algebra and killed in the universal enveloping algebra. | [Lean source](Cohn/formalization/Verify.lean) · [Project README](Cohn/README.md) | [Local kernel replay](Cohn/verification/replay-local.txt) |
| **Convex position under planar spread:** a lower bound of (n/D)^(2/3) / 1,310,720 and the fixed-exponent endpoint. | [Lean source](Valtr/formalization/Verify.lean) · [Project README](Valtr/README.md) | [Local kernel replay](Valtr/verification/replay-local.txt) |

## Read the papers

- [Divisor counts and the zero-defect conjecture for the weighted sieve](Greaves/paper/main.pdf) · [中文论文](Greaves/paper-zh/main.pdf) · [Project and formal proofs](Greaves/README.md)

- [Cohn's Lie algebra in prime characteristic](Cohn/paper/Cohn.pdf) — preprint, Lean endpoints, and verification records. The construction is presented as a proof of Cohn's original example. The repository does not claim priority for the underlying example.
- [Convex position in planar point sets with bounded spread](Valtr/paper/Valtr.pdf) — preprint, Lean endpoints, and verification records for the ordinary planar spread statement.
- [Interior dips in shifted Kronecker coefficients](Kronecker/paper/Kronecker.pdf) — preprint with finite Lean arithmetic and two exact computation programs. The representation-theoretic argument is identified separately from the machine-checked scope.

- [Vizing average degree conjecture for maximum degree 7 — R208 preprint](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/blob/main/paper/MAIN7_R208_preprint.pdf). The [dedicated repository](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7) retains its frozen proof layout and verification history.
- [Two Monotonicity Conjectures for Latin Tableaux](LTC/paper/latin_tableaux.pdf) — [project overview and exact verification scope](LTC/README.md). This manuscript also includes a Lean-checked finite counterexample in a list model for Conjecture 6.1 and additional results not fully formalized. Those are not listed above as fully formalized original-type results.

## Finite-field research package

- [Finite-field simultaneous prime values and joint parity obstructions](finite-field-prime-values/README.md) — CP20 internal release, with the manuscript, Lean development, and explicit open-proof status. It is not listed above as a completed main result.

## Inclusion and verification policy

- The main-results index lists only results with an explicit Lean theorem and recorded successful verification, without unresolved mathematical assumptions beyond the stated theorem hypotheses.
- Model-specific checks, incomplete formalizations and analytical extensions are distinguished from fully formalized results. They may be retained as supporting material, but are not promoted to the main-results index.
- Verification records distinguish local compilation from independent replay and disclose axiom dependencies and limitations. Formal verification is not a claim of external peer review or priority.

The [Greaves](Greaves/), [Latin tableaux](LTC/), [Cohn](Cohn/), [Valtr](Valtr/) and [Kronecker](Kronecker/) directories contain manuscripts, Lean sources and verification records. MAIN7 is linked rather than copied or moved, preserving its existing paths, frozen source hashes and CI evidence.
