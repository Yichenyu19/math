# Evidence and theorem crosswalk

## Reproducible checks

[GitHub Actions run](https://github.com/Yichenyu19/math/actions/runs/49970810442) · [Workflow](../../.github/workflows/greaves.yml) · [Statement map](manuscript-concordance/README.md) · [Bilingual PDF checks](manuscript-build/pdf-audit.txt)

The workflow checks the [frozen source manifest](../formalization/SHA256SUMS), builds 397 source modules in a fresh project directory, runs [Verify.lean](../formalization/Verify.lean) at trust level zero and invokes Lean's fresh replay on the endpoint module GreavesBothTheorems. The final step checks the reported axiom sets for all 16 declarations requested in Verify.lean. Mathlib is pinned and uses its upstream cache.

The two manuscripts were revised without changing any file in the formalization directory. The source manifest has SHA-256 digest 9a1d3b11830764bfb58157e97a3cb37185b66df6c202751892d4dddc4a07666f.

## Scope of the formal statements

| Mathematical statement | Lean declaration | Scope |
|---|---|---|
| All-moduli counterfamily (strong statement) | `GreavesMertens.r37_all_moduli` | A uniform discrepancy bound for every positive integer modulus; a fixed power saving in element size; every element has too many distinct prime factors |
| Fixed all-moduli counterfamily at the sieve level | `GreavesMertens.fixed_counterfamily` | The strict size inequality with a fixed `g<R` |
| Negation of the formalized zero-defect implication | `GreavesMertens.greaves_zero_defect_negated` | Statement is spelled out in the endpoint receipt and Lean definitions |
| General dimension-one summed-remainder version | `GreavesGeneral.fixed_general_counterfamily` | At a constant-rescaled level, not an unqualified claim about every choice of level or density |
| Exact floor counts at the finite level | `GreavesMertens.r36_exact_floor_counterfamily` | Separate witness, not the all-moduli set |

Source reference: G. Greaves, [*A comparison of some weighted sieves*](https://doi.org/10.4064/-17-1-143-153), pp. 143–146, particularly displays (1), (8), (9), (10). The manuscript specifies the modulus range and the strict quantified implication being contradicted.

## Historical local records

These logs predate the editorial revision and are separate from the GitHub run.

- `lean-r05d-endpoint-receipt.log` contains printed endpoint statements and their axiom dependencies from the original replay.
- `lean-r05d-independent-replay.log` contains the original fresh kernel replay record.
- The main endpoints list only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Consult the full receipt for individual declarations.
- Publication of a preprint is not external peer review. This repository does not assert a world-first result or optimal defect.
- `lean-r05d-public-clean-build.log` is the clean rebuild and fresh replay of the exact released source tree bundled here, including the preserved upstream copyright notice.
