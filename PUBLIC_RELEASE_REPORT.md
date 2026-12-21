# Public release acceptance report

Date: 21 December 2026
Repository: `Yichenyu19/math`
Audited base: `fc2c949256472454a16286e0ad3f07478841d430`
Publication branch: `codex/prepare-three-preprints`

## Result

The public index now identifies the author, affiliation, contact email, five projects in this repository and the dedicated Vizing repository. Each project page separates manuscript arguments, Lean declarations, local kernel replay, finite arithmetic, exact programs, hosted Actions evidence and unresolved peer-review or priority status.

## Checks completed

- `git diff --check` passed after LF normalization.
- Markdown link scan covered 42 files and found zero broken relative links.
- All five `CITATION.cff` files passed the CFF 1.2.0 JSON Schema check. They use Zhen Wang, 王震, the School of Mathematics, China University of Mining and Technology, Xuzhou, China, and `w1957474816@gmail.com`.
- Cohn current replay passed with 8 modules, 138 safe declarations, 93 theorems and `Lean.Environment.replay`.
- Valtr current replay passed with 27 modules, 252 safe declarations, 195 theorems and `Lean.Environment.replay`.
- Kronecker current Lean replay passed with one module, 34 safe declarations and 20 theorems. The two implication theorems use `propext` and `Quot.sound`. The arithmetic declarations have no axioms.
- `node verify.mjs` and `node jacobi-trudi.mjs` both passed. They reproduced `1,2,6,5,6,2,1` and matched the certificate and trace hashes.
- LTC strict Lean compilation and both finite Python checks passed. The paper校样 has six pages, complete title and author metadata, and unchanged rendered pages apart from the added email.
- Cohn, Valtr and Kronecker manuscripts were rebuilt from TeX and BibTeX with no warnings. Their five-page PDFs matched the supplied PDFs in extracted text and 108 dpi page rendering.
- No tracked `.lake`, `.olean`, `.ilean`, `node_modules`, `__pycache__` or `.venv` files were found.
- No `sorry`, `sorryAx`, `admit`, custom `axiom` or `native_decide` was found in the candidate Lean sources.
- Existing Greaves build artifacts containing a temporary TeX font path were sanitized. No absolute local path remains in the public text scan.

## Evidence boundaries

Cohn attributes the construction to Cohn and makes no priority claim. Valtr only advertises the ordinary planar spread result. Kronecker explicitly says that Lean checks finite arithmetic and implications from supplied values, while the representation-theoretic argument and the two exact programs remain separate evidence. Local replays are not remote CI and none of these checks is peer review or a publication decision.

## Licensing

No repository-wide license was added to `math`. The public index states that licensing of original material is pending. Existing third-party notices remain in force.

## Remaining limitations

The three new project directories have local replay records but no dedicated GitHub Actions workflow in this branch. The manuscript claims, literature priority and peer-review status remain open. The Vizing repository has its own frozen R162 software license and verification history.
