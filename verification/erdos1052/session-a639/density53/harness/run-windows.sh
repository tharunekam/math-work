#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$CLEAN_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
export OMA_FC="$PWD/formal" OMA_CHECK_GIT_SOURCE=1
runner="$PWD/research/verification/erdos1052/registered11-a091/runner.py"
case "$1" in
  common)
    python3 -I - "$OMA_FC/lakefile.toml" <<'PY'
from pathlib import Path
import sys
f=Path(sys.argv[1]); t=f.read_text(encoding="utf-8")
for library in ("OMAStatements","OMAReductions"):
    if f'name = "{library}"' in t: raise ValueError("Unclean FC project")
    (f.parent/library).mkdir(exist_ok=True)
    t+=f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
f.write_text(t,encoding="utf-8")
PY
    (cd "$OMA_FC" && lake build '+FormalConjectures.ErdosProblems.«1052»') > results/fc1052.log 2>&1 || { tail -80 results/fc1052.log; exit 1; }
    ;;
  terminals)
    python3 -I "$runner" prebuild-terminals
    python3 -I "$PACKET/check_batch.py"
    ;;
  application)
    python3 -I "$runner" application
    ;;
  *) exit 2 ;;
esac
