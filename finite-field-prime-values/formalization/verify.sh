#!/usr/bin/env bash
set -euo pipefail
mkdir -p logs
check() {
  local log="logs/$1.log" rc=0; shift
  { printf '+ '; printf '%q ' "$@"; printf '\n'; "$@" || rc=$?; echo "exit=$rc"; } >"$log" 2>&1
  cat "$log"
  return "$rc"
}
check version lean --version
check lake-version lake --version
check build lake build
check inherited lake env lean CP20.lean
check axioms lake env lean Audit.lean
python3 - <<'PY' | tee logs/checks.log
from pathlib import Path
import re
s=Path('logs/axioms.log').read_text()
checks=Path('Audit.lean').read_text().count('#print axioms ')
results=s.count('depends on axioms:')+s.count('does not depend on any axioms')
assert results==checks,(results,checks)
bad=set()
for a in re.findall(r'depends on axioms: \[([^\]]*)\]',s):
 bad.update(set(a.split(', '))-{'propext','Quot.sound','Classical.choice'})
assert not bad,bad
print('Axiom reports checked:',results,'; only standard axioms (or none).')
PY
