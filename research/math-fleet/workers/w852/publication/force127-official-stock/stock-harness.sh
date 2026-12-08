#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$CLEAN_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
canonical="$PWD/canonical"
formal="$PWD/formal"
result="$PWD/result"
contract="$PWD/harness/research/math-fleet/workers/w852/publication/clean-stock-windows/$CLEAN_CASE.json"
file=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["proof"])' "$contract")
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
python3 -I - "$result/verdict.json" "$contract" <<'PY'
import json, re, sys
from pathlib import Path
d, contract = (json.loads(Path(p).read_bytes()) for p in sys.argv[1:])
assert d["verdict"] == "accepted" and d["ok"] and not d["errors"], d
assert d["file"] == contract["proof"] and d["target"] == contract["target"] and d["theorem"] == "OMA.solution"
match = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", d["log"])
assert match and set(map(str.strip, match[1].split(","))) <= {"propext","Classical.choice","Quot.sound"}, d["log"]
PY
