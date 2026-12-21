# Verification record

The current branch was replayed locally on 21 December 2026 with Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`). The current transcript is [`replay-current.txt`](replay-current.txt). It reports one local module, 34 safe declarations and 20 theorems. The S6 class arithmetic has no local axioms. The two implication theorems use `propext` and `Quot.sound`.

The two Node.js programs independently reproduce the seven width-four values and compare their class records with `certificate.json`. The representation-theoretic decomposition remains a paper argument. The older replay and exact-computation records are retained for provenance.

The replay and exact computations are local checks. They are not hosted CI results or peer-review decisions.
