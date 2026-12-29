# An upper bound of 303/50 for the Kalton–Roberts constant

Zhen Wang, School of Mathematics, China University of Mining and Technology, Xuzhou, China.

This manuscript gives the upper bound K_KR ≤ 303/50 = 6.06 for approximation of normalized approximately additive real set functions by finitely additive signed measures. It does not determine the optimal value of K_KR.

The present package supplements the same manuscript with its complete reproducibility materials. It is not an additional mathematical paper.

## Files and exact verification

- J0660-preprint.pdf — original 12-page manuscript.
- paper.tex — corresponding AMS LaTeX source.
- certificate.json — the complete rational 200-cell interval cover and strategies of Section 6.
- check_certificate.py — independent implementation of the four mathematical tests (six encodings) actually used, including exact polynomial upper bounds and priority interval bonuses.
- source_verifier.py — original exact replay with the same interval table embedded as a literal.
- independent.stdout.txt and source.stdout.txt — fresh actual outputs.
- CERTIFICATE-SHA256SUMS.txt — content integrity manifest.

To verify using Python 3 and only the standard library, from the directory containing this README:

    python3 -I check_certificate.py
    python3 -I source_verifier.py

Do not run either checker with Python optimization options (-O or -OO): their assertions are needed. Both scripts should exit with status 0 and report 200 cells and minimum strict margin 222143/6000000000 at M=303/50. The verifier checks the coverage of the entire interval [0,1/2] and every required inequality with rational arithmetic. It does not prove the probabilistic and functional-analytic arguments, which are given in the manuscript. No numerical optimization or third-party dependency is required for verification.

To compile the LaTeX source using a standard TeX installation, run pdflatex paper.tex twice.

## Context

The manuscript concerns the same normalized constant as Kalton–Roberts (1983), Bondarenko–Prymak–Radchenko (2013), and Ho–Kania, "A new bound for the Kalton–Roberts constant", arXiv:2606.06807v2. In particular, the standard finite-algebra compactness reduction and rational extremal-family construction follow the approach in Ho–Kania's Section 2. The distinct contribution proposed here is the fixed-family pseudoforest recombination with matching cancellation, retained deficits, priority-root intervals, and the resulting numerical bound. The previous published bounds and latest checked preprint comparison, as well as the difference from affine modularity constants, are discussed in the manuscript.

The manuscript discloses substantial generative AI assistance. Although the finite arithmetic was independently reimplemented and replayed, this is not an end-to-end Lean formalization or an externally peer-reviewed result.
