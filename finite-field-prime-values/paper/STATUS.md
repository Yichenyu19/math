# Scope of the general finite-field draft

This status page concerns [the general draft](CP20-paper.pdf). See the separate [characteristic-two preprint](inseparable-quadratics.pdf) and [verification record](../verification/characteristic-two.md) for the single-quadratic count and the separate fixed pair.

## Claim boundary

The paper is a candidate finite-field Bateman–Horn-type result. It is not a proof of the integer Bateman–Horn conjecture and it is not currently a complete formal proof of its general finite-field asymptotic theorem.

## Evidence levels

- **Formalized local results** — Lean declarations compile in the supplied development and are checked by `#print axioms`.
- **Conditional results** — the statement is proved only after explicitly supplied geometric, trace, or classwise-constancy hypotheses.
- **Paper claims under review** — the manuscript gives an argument, but the full dependency chain has not been independently checked.
- **Open** — no complete proof is present in the current package.

## Characteristic-two obstruction in the general draft

In characteristic two, the quadratic family `F^2 + c^2 T` admits a joint sign relation when the inverse-parameter relation vanishes. The R24 Lean files include the equation-(7) route and a three-form exclusion theorem under the stated hypotheses. This is a finite-field obstruction result, not an asymptotic prime-value theorem.

## Open main-chain items

1. General relation-product periodicity and Lemma 1.1.
2. General middle-range estimates in Proposition 3.1.
3. Geometric closure, smoothness, and dimension of the exceptional loci.
4. Cohomological cancellation and Lang descent.
5. The actual separable/inseparable trace comparison.
6. The general joint Möbius moment and singular-series convergence.
7. The complete Theorem 1.2 with its quantifier order and error term.

These gaps concern the general theorem. A proof for a single inseparable quadratic or a lower bound for one fixed pair does not supply the missing joint estimate.
