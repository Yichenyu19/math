# Exact interval certificates for the external common-circle odd-area theorem

These supplementary source files reproduce the finite interval comparisons in the accompanying article, The sharp odd area of concyclic unit disks and its equality cases (see its exact interval verification and equality classification sections). They are computer-assisted certificates for the inequalities used in the analytic construction, not a numerical search over disk configurations and not a standalone proof of the theorem.

## Requirements and replay

Use Node.js (tested with v24.24.0; BigInt required). No npm installation, network access, or external libraries are necessary.

From this directory:

    node replay-all.js

The runner executes the four baseline checks and the separate strict equality replay, compares each returned JSON object with expected.json, and exits with a failure if any process or comparison fails. A typical run takes tens of seconds.

Individual commands:

    node 01-left-window.js
    node 02-middle-left.js
    node 03-right-middle.js
    node 04-monotone-middle.js
    node replay-strict.js

The exact baseline range outputs are:

- 01-left-window.js: from R=1+10^-6 to 1.020, 157 radius bands, 7189 active curvature blocks.
- 02-middle-left.js: from R=1.020 to 1.068, 181 bands, of which 42 are prefix and 139 are nonendpoint selection checks, 2743 active curvature blocks.
- 03-right-middle.js: 226 bands from R=1.0679 through the upper bracket 1.118034 for sqrt(5)/2, applied on the range through sqrt(5)/2.
- 04-monotone-middle.js: three bins and 204 intervals from the lower bracket 1.118 for sqrt(5)/2 to R=1.75, applied on the range beginning at sqrt(5)/2.
- replay-strict.js: verifies the strict margin tests for the right-middle 226 bands and monotone 204 intervals.

Analytic interval computations use outward rounding with BigInt scale 10^22. The first three programs' radius endpoints are in billionths; the fourth uses millionths. Integer midpoint computations are exact at their stated scales. The mathematical derivation, the admissible domain and tail bounds for the elementary functions, and the non-computational radius ranges are explained in the article.

## Strict replay inputs

strict-right-input.js and strict-monotone-input.js are the distinct, byte-preserved, non-standalone versions used for the equality verification. They lack the direct execution wrappers appearing in the corresponding baseline files. Do not substitute the baseline files for them. strict-verifier.js tests that the final non-strict guard appears exactly once in each input, substitutes the specified strict guard, and runs that exact modified source. replay-strict.js reads those two fixed local inputs. Do not provide arbitrary external JavaScript to the strict runner.

CERTIFICATE-SHA256SUMS.txt records the bytes of the code, expected output and this documentation. A successful run verifies the finite interval checks; it is not a certificate of the original analytic reductions, external peer review, or Lean formalization.
