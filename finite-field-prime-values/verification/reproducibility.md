# Reproducibility

## Toolchain

- Lean: `leanprover/lean4:v4.34.1`
- Lake manifest: `formalization/lake-manifest.json`

## Commands

```powershell
Set-Location finite-field-prime-values/formalization
lean --version
lake --version
lake build
lake env lean CP20.lean
lake env lean Audit.lean
```

## Expected checks

The default public CI replays `CP20.lean` and reports the four auxiliary declarations and their standard axiom dependencies. `Audit.lean` prints the axiom report for the R24 declarations. The allowed standard dependencies are documented in the source package. The presence of a successful build does not upgrade the mathematical status of the paper’s unformalized main theorem.

## Clean replay

For an independent replay, clone the repository into a fresh directory and run the commands above without copying any `.lake` directory from another checkout. Network access may be required for the locked Lake dependencies.

## Source integrity

`CP20-source-SHA256SUMS.txt` records the source-package hashes from the downloaded CP20 archive. The Lean R24 archive hash is recorded in the project handoff and release notes.