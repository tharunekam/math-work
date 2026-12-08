#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$CLEAN_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
checkout="$PWD/checker"
export OMA_FC="$PWD/formal" OMA_CHECK_GIT_SOURCE=1
results="$PWD/results"
packet="$PWD/$PACKET"
mkdir -p "$results"
python3 -I - "$OMA_FC/lakefile.toml" <<'PY'
from pathlib import Path
import sys
file=Path(sys.argv[1])
text=file.read_text(encoding="utf-8")
for library in ("OMAStatements","OMAReductions"):
    if f'name = "{library}"' in text: raise RuntimeError("Unclean FC project")
    (file.parent/library).mkdir(exist_ok=True)
    text+=f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
file.write_text(text,encoding="utf-8")
PY
(
  cd "$OMA_FC"
  lake build '+FormalConjectures.ErdosProblems.«1052»'
  for input in "$packet"/proofs/*.lean; do
    module=$(awk 'NR==1 && $1=="import" && NF==2 {print $2}' "$input")
    [[ $module == OMAReductions.R_Erdos1052_erdos_1052_* ]]
    lean --run "$checkout/tools/oma_stage.lean" "$checkout" "$module" --git
    lake build "$module"
  done
) 2>&1 | tee "$results/prebuild.log"
python3 -I "$packet/check_batch.py"
