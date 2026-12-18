# Windows replay note

Date of this replay is recorded by the Git commit and CI logs.

- `lean env lean CP20.lean` passed in the isolated publication checkout.
- The full `lake build` reached the CP20 target and then failed while rebuilding unrelated dependency modules because the installed Windows Lean toolchain lacks several `.private`, `.ir`, and related library artifacts requested by the pinned dependency build. This is an environment/toolchain artifact failure, not a CP20 source diagnostic.
- The source package includes a successful baseline log from its original clean environment. GitHub Actions is the independent clean replay for the public checkout.

The failed local dependency replay is retained as a limitation. It must not be reported as a successful full-project verification.