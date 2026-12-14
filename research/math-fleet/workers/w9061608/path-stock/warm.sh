#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
canonical="$PWD/canonical"
formal="$PWD/formal"
result="$PWD/result"
contract="$PWD/harness/research/math-fleet/workers/w9061608/path-stock/inputs.json"
module=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["target_module"])' "$contract")
cd "$formal"
# Prime only the accepted ancestor chain on the pinned formal project.
mkdir -p OMAReductions
python3 -I - <<'PY'
from pathlib import Path
path = Path("lakefile.toml")
text = path.read_text(encoding="utf-8")
if 'name = "OMAReductions"' not in text:
    with path.open("a", encoding="utf-8", newline="\n") as out:
        out.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$result/stage.log" 2>&1
lake build "$module" > "$result/prerequisite-build.log" 2>&1 || { tail -100 "$result/prerequisite-build.log"; exit 2; }
lean --version > "$result/lean-version.txt"
cd "$canonical"
git diff --exit-code HEAD
git rev-parse HEAD > "$result/checked-commit.txt"
# The warm phase has no submission file. The matrix calls check.sh separately.
