PPW9: reproducible interval witnesses
Run from this directory in a clean copy; writing logs elsewhere is fine.
All decimals in the manuscript comparisons are rationals. The independent checker requires IEEE-754 binary64, round-to-nearest, and no fast-math or fused multiply-add contraction. Tested: Node 24.24.0, g++ 14.2.0, Python 3.12.16, SymPy 1.14.0, x86-64 Linux.

First implementation (no NPM dependencies):
  node far.mjs > my-far.jsonl
  node medium.mjs > my-medium.jsonl
  node high.mjs > my-high.jsonl
All three must exit zero. The first and second repeat several Bessel and trace checks. The medium generator proposes witnesses; the checks that follow do not assume its numerical accuracy. The reconstructed upstream high log, corrected-source-high.jsonl, contains the same 39 mathematical output lines as high.jsonl plus one externally appended summary flag. The archived high.mjs itself does not print that summary line. far.jsonl, medium.jsonl and high.jsonl are actual complete stdout, not hand-entered summaries.

Independent implementation (same analytic reduction; different code, Bessel normalization, polynomial coordinate, arithmetic and box subdivisions):
  python3 make_coeff.py
  python3 audit_algebra.py
  g++ -O2 -std=c++17 -ffp-contract=off audit.cpp -o check9
  gzip -dc slopes.txt.gz | ./check9 0
  ./check9 1
  ./check9 2
  ./check9 3
Check pipeline exit status (e.g. set -o pipefail in bash). The algebra script requires SymPy. It regenerates the header as well. The independent executable consumes the frozen integer slopes, never approximate eigenvalues or an approximate contraction test. Mode 0 must print l=5..119 without any skip. Modes 1 and 2 cover the continuous parameter rectangle including u=0. Mode 3 checks the entire two backward trace splines [1,8]. The Python algebra script also checks all 230 infinite medium tails, both infinite trace tails, analytic far-sector constants and low-mode inequalities. No internet or special hardware is required. Coefficient normalization in the second implementation is deliberately different, so its displayed numerator margins should not be compared directly with the first.

Witness format (gzip, ASCII):
  per-degree header: l, number of nodes, scalar left-limit ordinate at r=1, scalar right-limit ordinate at r=1
  then one row per node: integer radius numerator (denominator 5000), scalar ordinate and vector ordinate (denominator 10^8).
The scalar node value at r=1 is replaced by the two header values according to the side. The same vector node value is used on both sides. A downward slope jump of 10^-4 is used at each outer spline endpoint. Bounds from the compact origin check are for P/(s*c). Other compact bounds are for P/c.
To regenerate a proposed alternative witness with the first implementation's floating generator, optionally use:
  node propose-slopes.mjs | gzip -n > slopes-new.txt.gz
Library math functions and hence proposed integer ordinates need not be identical across platforms. A changed witness requires rerunning the tail and compact checks on the same witness; no such regeneration is needed for the supplied frozen witness.

Expected results are audit-algebra.txt, audit-{medium,high-inside,high-outside,traces}.txt. Every accepted interval must have a strictly positive lower bound for both the residual and k. No claim of Lean or independent human verification. This supplement pertains only to dimension nine.
