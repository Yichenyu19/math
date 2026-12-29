# The isoperimetric profile of the nine-dimensional Euclidean slab

Zhen Wang, School of Mathematics, China University of Mining and Technology, Xuzhou, China.

The manuscript determines the relative isoperimetric profile of R^8 × (0,1) at every positive volume and states the classification of all minimizers, with half-balls and cylinders at a single transition volume. The scope is ambient dimension nine in the Euclidean slab; it does not assert the corresponding profile of a bounded cube, a general torus or other dimensions.

This package supplements the same manuscript with the complete exact arithmetic reproducibility files. It is not a separate paper.

## Files

- J0955-preprint.pdf — original eight-page English manuscript.
- paper.tex — AMS LaTeX source.
- cover.json — the 212 ordinary parameter cells, with integer endpoints on the grid 2^-25; the small-parameter corner is specified in the checker itself.
- verify.js — standalone exact BigInt directed-rounding interval verifier (grid 2^-80).
- result.json — complete fresh, deterministic output from executing the checker.
- CERTIFICATE-SHA256SUMS.txt — content integrity manifest.

## Reproduction

From the directory containing this README, use Node.js with BigInt support (tested with v24.24.0). No third-party npm package or network access is needed.

    node verify.js cover.json > replay.json

The output should be identical to result.json. The input contains only the ordered interval partition, designation of comparison side and quadrature resolution; the checker recomputes the derivative bounds, interval enclosures, uniform discount and sign inequalities. It does not read result.json as an input.

Expected summary:

- status: PASS
- ordinary cells: [148,64] (cylinder, half-ball)
- small-parameter corner sign gap: 36652286411023196858
- minimum ordinary sign gaps: [229481976492409404,206883246426755005]
- minimum half-ball feasibility gap: 271933397146818132366844
- maximum discount: 3010658154553766702832

All gaps and the discount are expressed as integer units of 2^-80; see Section 5 of the manuscript. The checker tests entire closed parameter cells, not merely central-point samples. The geometric reduction and interval-enclosure justification are in the manuscript, not established by the arithmetic checker alone.

To compile the manuscript from its source, use a standard TeX installation and run pdflatex paper.tex twice.

Substantial generative AI assistance is disclosed in the paper. This is a computer-assisted proof candidate; a fresh exact replay is not independent human peer review or an end-to-end Lean proof.
