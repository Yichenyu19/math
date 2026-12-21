# Public release checks

21 December 2026 · [Index](README.md) · [Reproduction](REPRODUCTION.md) · [SHA-256](PUBLIC_SHA256SUMS.txt)

This review compares the public branch with [the merged baseline](https://github.com/Yichenyu19/math/tree/830a489b6bde7770ba3d926a35155fa73b99237d). [The manuscript and Lean source revision](https://github.com/Yichenyu19/math/tree/0e009b2cc05a36020a6101aaf2711ebfaee5ede3) fixes the inputs for citation. These checks concern the supplied files. They do not establish publication, peer review or historical priority.

## Mathematical scope and local execution

| Project | Evidence checked | Limit |
| --- | --- | --- |
| [Finite-field Bateman–Horn](finite-field-prime-values/verification/characteristic-two.md) | Lean 4.34.1 compiled 47 project modules and the verification entry point. The separate Lake build completed 2,744 jobs. All ten reports contain only the three standard axioms. | One inseparable quadratic in characteristic two and a separate explicit binary pair. The [general draft](finite-field-prime-values/paper/STATUS.md) remains open. |
| [Cohn](Cohn/verification/README.md) | Lean 4.24.0 compiled and replayed eight modules, 138 safe declarations, 93 theorems. | The construction is Cohn’s. The dimension estimate is a paper argument. |
| [Valtr](Valtr/verification/README.md) | Lean 4.24.0 replayed **29** modules in groups of 2 and 27, with 115 and 252 safe declarations respectively. | The matching upper bound needs the literature and a paper argument. |
| [Kronecker](Kronecker/verification/README.md) | One Lean module, 34 safe declarations, 20 theorems. Node.js 24.15.0 ran both algorithms. They agreed on 144,759 classes and the sequence 1, 2, 6, 5, 6, 2, 1. | The two Lean implications assume coefficient values. The representation theory is on paper. |
| [Latin tableaux](LTC/verification/README.md) | Both Lean 4.34.1 files passed with warnings treated as errors. Both Python checks passed, including counts 88 and 64. | The finite counterexample uses a list model. The original-type endpoints cover Conjecture 6.2. |
| [Weighted sieve](Greaves/evidence/README.md) | The 405 formalization checksums and four manuscript digests matched. [Hosted run 49970810442](https://github.com/Yichenyu19/math/actions/runs/49970810442) succeeded at `7fd9d59`. | The hosted result belongs to that revision. No new local build of the entire sieve proof is claimed. |

For Cohn and Valtr, the fresh builds used upstream artifacts at the pinned revisions after a dependency download failed in one checkout. All 44 candidate Lean input digests match the new transcripts. Sixteen entries in the earlier transcripts differ because of terminal line endings. Historical transcripts are preserved. The three projects use `Lean.Environment.replay` for safe declarations, with skipped entries counted in each log.

The [finite-field workflow](.github/workflows/cp20.yml) checks the source list and four auxiliary declarations in `CP20.lean`. It does not run `VerifyBH.lean` or the three other preprint replays. The general and integer Bateman–Horn conjectures are outside the verified claims.

## Local kernel replay for the finite-field results

The two builds of [VerifyBH.lean](finite-field-prime-values/formalization/VerifyBH.lean) produced identical [types and axiom reports](finite-field-prime-values/verification/VerifyBH.txt). After the direct compilation at trust zero, Lean 4.34.1 replayed the imported environment from an empty kernel environment. The command was `leanchecker --fresh --verbose VerifyBH`. Its complete standard output was

```text
replaying VerifyBH with --fresh
```

The process exited with status 0. This is a local kernel replay of the named import closure. It is separate from both the Lake build and the hosted CP20 workflow. The [formalization manifest](finite-field-prime-values/formalization/SHA256SUMS) has SHA-256 digest `08d0365686ab3ed92449110353ba709c54a0be2f27f3a101a06bb096ddd181fe`. See the [commands](finite-field-prime-values/verification/reproducibility.md) and [scope](finite-field-prime-values/verification/characteristic-two.md).

## Manuscripts

- Cohn, Valtr and Kronecker each have five pages. The eight cited records match their BibTeX keys and regenerated bibliographies. The final pdfLaTeX passes produced the same extracted text and 108 dpi page renderings as the supplied files. Recompiled PDFs can differ at the byte level.
- The characteristic-two preprint has 24 pages, a theorem-to-source table and an AI disclosure. Its six embedded references resolve in the TeX build. The separate 46-page general draft has an expanded affiliation. Text and 90 dpi renders on pages 2–46 were unchanged.
- The six-page Latin tableaux paper adds contact and metadata. Text other than the email matched, and pages 2–6 matched at 100 dpi. The existing English and Chinese weighted-sieve PDFs have 37 and 31 pages.
- All eight PDFs were checked for title, author, affiliation and email, using the Chinese name and affiliation for the Chinese edition.

## Integrity and reuse

The [full manifest](PUBLIC_SHA256SUMS.txt) covers the tracked tree except itself. [The checker](check_release.py) verifies both Git blobs and working files. The [finite-field manifest](finite-field-prime-values/verification/CP20-source-SHA256SUMS.txt) covers only public files from this tree. No project cache, local research archive or authentication material is included in the proposed changes.

The checks include whitespace, exact-case relative Markdown paths and anchors, CFF 1.2.0, manuscript citation entries, and a Lean source scan excluding comments and strings. No active proof placeholders or custom axiom declarations were detected. Two journal pages restricted or failed automated access during the external link check. Crossref confirmed the Cohn and Greaves DOI records.

Original licensing remains pending. The [Greaves notice](Greaves/formalization/third-party/NOTICES.md) is limited to attributed upstream material. The [separate Vizing repository](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7) has its own license and verification record.
