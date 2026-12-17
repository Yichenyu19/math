# Counterexamples to the zero-defect prediction for the weighted linear sieve

Lean sources corresponding to the manuscript of the same title (revision D). Let
`ω(n)` be the number of **distinct** prime factors of `n`. The two results use
different finite sets of positive integers.

- **All moduli.** There are absolute constants `δ, κ > 0`, `C ≥ 0` and `R₀`.
  For every fixed integer `R ≥ R₀` and sufficiently large integer `X`,
  some set `A` of size `X` has `|#{a ∈ A : d ∣ a} − X/d| ≤ C` for
  **every** positive integer `d`. Each `a ∈ A` lies in
  `(X^(R−δ)/2, X^(R−δ)]` and has `ω(a) > R`.
- **Exact finite level.** There are absolute constants `c > 0` and `R₀`.
  For every fixed `R ≥ R₀` and sufficiently large integer `D`, a set
  `A` of size `X = ceil(D·(log D)^50)` has exactly `floor(X/d)`
  multiples of each `1 ≤ d ≤ D`. Each `a ∈ A` satisfies
  `a < D^(R−c)` and `ω(a) > R`.

At the level `D = X/(log X)^2`, the first theorem gives a fixed exponent
`g < R` with all entries strictly below `D^g`. This contradicts the
zero-defect prediction under the divisor-count hypothesis discussed by
[Greaves (1985), pp. 143–146](https://doi.org/10.4064/-17-1-143-153).
There is also a formal corollary under the dimension-one and summed
remainder conditions at a constant-factor smaller level. No specific
small `R` or optimal defect is claimed.

## Reproduce

Requirements: Bash, Python 3, Git, GNU coreutils and [Elan](https://github.com/leanprover/elan).
Use Lean **4.34.1**, commit `5045d0056413266e57c625dcd7c365b10e377c52`, and
[Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
From the extracted project root:

```sh
sha256sum -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.34.1
git clone --branch v4.34.1 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib4
export MATHLIB_DIR="$(cd ../mathlib4 && pwd)"
bash build.sh --cache
```

With the same dependency checkout and an existing cache, use `bash build.sh`
instead; the build does not contact the network in this mode provided
Mathlib and its manifest dependencies and cache are already present.
Set `BUILD_JOBS=1` for a lower-memory build, or `FRESH_REPLAY=1` to add
an independent `leanchecker --fresh` replay of the endpoint module.

`Verify.lean` prints the theorem types and axiom dependencies. Start with
`GreavesMertens.r37_all_moduli`, `GreavesMertens.r36_exact_floor_counterfamily`,
`GreavesMertens.fixed_counterfamily`, and
`GreavesGeneral.fixed_general_counterfamily`. No analytic estimate or
packet law is an extra hypothesis to these endpoint statements.
The axiom output is limited to `propext`, `Classical.choice` and `Quot.sound`.
This is a machine check of the Lean statements, not peer review of the
manuscript or a claim of priority. Generative AI assisted with proof
development, formalization, checking and writing.

See [third-party notices](third-party/NOTICES.md) for upstream attribution.
