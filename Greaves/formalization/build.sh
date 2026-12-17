#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
tc=leanprover/lean4:v4.34.1
commit=d13f23b723b8a846827a245b89c10fc7d3f11612
ml="$(cd "${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned Mathlib checkout}" && pwd -P)"
test "$(cat lean-toolchain)" = "$tc"
test "$(elan run "$tc" lean --githash)" = 5045d0056413266e57c625dcd7c365b10e377c52
test "$(cat "$ml/lean-toolchain")" = "$tc"
if git -C "$ml" rev-parse --show-toplevel >/dev/null 2>&1 &&
   [ "$(git -C "$ml" rev-parse --show-toplevel)" = "$ml" ]; then
  test "$(git -C "$ml" rev-parse HEAD)" = "$commit"
  git -C "$ml" diff --quiet HEAD --
fi
printf '%s  %s\n' \
  61d699d8ace6240934a751f1b1951339090d6e380b505041632227dd7eb73a29 Mathlib.lean \
  8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67 lake-manifest.json \
  274e720ccc7dbabeb9fbf362290dc7e5ed2c5175fbade0ef20cc19b1331affaf lakefile.lean |
  (cd "$ml" && sha256sum --quiet -c -)
if [ "${1:-}" = --cache ]; then
  mapfile -t imports < <(grep -h '^import Mathlib\.' "$base"/src/*.lean |
    awk '{gsub(/\./,"/",$2);print $2".lean"}' | sort -u)
  (cd "$ml" && unset LEAN_PATH && elan run "$tc" lake exe cache get "${imports[@]}")
elif [ "$#" -ne 0 ]; then
  echo 'usage: bash build.sh [--cache]' >&2; exit 2
fi
dir="$(mktemp -d "$base/build.XXXXXXXX")"
printf 'Lean: '; elan run "$tc" lean --version
printf 'Mathlib revision: %s\nBuild object directory: %s\n' "$commit" "$(basename "$dir")"
mlpath="$(cd "$ml" && unset LEAN_PATH && elan run "$tc" lake env printenv LEAN_PATH)"
export LEAN_PATH="$dir:$mlpath"
export LEAN_NUM_THREADS=1
export BUILD_JOBS="${BUILD_JOBS:-4}"
cd "$base/src"
python3 ../parallel-build.py "../$(basename "$dir")" $(find . -maxdepth 1 -name '*.lean' -printf '%f\n' | sed 's/\.lean$//' | LC_ALL=C sort)
cd "$base"
elan run "$tc" lean --trust=0 Verify.lean
printf 'Build and theorem checks successful.\n'
if [ "${FRESH_REPLAY:-0}" = 1 ]; then
  elan run "$tc" leanchecker --fresh --verbose GreavesBothTheorems
  printf 'Fresh replay successful.\n'
fi
