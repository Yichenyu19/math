# Verification record

The current branch was replayed locally on 21 December 2026 with Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) using the pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The current transcript is [`replay-current.txt`](replay-current.txt). It reports 27 local modules, 252 safe declarations and 195 theorems. No local axioms were introduced. The principal endpoints are the planar lower bound and the fixed-exponent statement, with dependencies only on `propext`, `Classical.choice` and `Quot.sound`.

The older [`replay.txt`](replay.txt) and [`replay-local.txt`](replay-local.txt) are retained historical records for the preceding source bytes. The literature upper bound and the paper's adjustment argument are identified separately in the manuscript and README.

The replay is a local check. It is not a hosted CI result or a peer-review decision.
