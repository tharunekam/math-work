#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$MORDELL_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
canonical="$PWD/canonical"
formal="$PWD/formal"
result="$PWD/result"
contract="$PWD/harness/research/math-fleet/workers/w9061616/checker/inputs.json"
module=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["target_module"])' "$contract")
file=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["proof"])' "$contract")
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
sha256sum "$file" > "$result/proof.sha256"
printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$result/verdict.json" > "$result/command.txt"
rc=0
OMA_FC="$formal" bash tools/check.sh "$file" "$result/verdict.json" > "$result/stdout.log" 2> "$result/stderr.log" || rc=$?
printf '%d\n' "$rc" > "$result/exit-code.txt"
cat "$result/stdout.log" "$result/stderr.log"
test -s "$result/verdict.json" && cat "$result/verdict.json"
test "$rc" -eq 0
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["verdict"]=="accepted" and d["file"]==sys.argv[2] and d["theorem"]=="OMA.solution" and d["target"]=="OMA.R_oeis_a075788_R1_H3_R1.H2" and not d["errors"]' "$result/verdict.json" "$file"
