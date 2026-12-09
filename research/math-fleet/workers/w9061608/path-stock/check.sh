#!/usr/bin/env bash
set -eu -o pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix
formal="$PWD/formal"
result="$PWD/result"
cd canonical
git diff --exit-code HEAD
index="$1"
file="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["files"][int(sys.argv[2])]["path"])' "$result/clean-tree.json" "$index")"
receipt="$result/check-$index"
mkdir -p "$receipt"
git rev-parse HEAD > "$receipt/checked-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
python3 -I - "$result/clean-tree.json" "$index" "$file" <<'PY'
from pathlib import Path
from hashlib import sha256
import json, subprocess, sys
item = json.loads(Path(sys.argv[1]).read_bytes())["files"][int(sys.argv[2])]
path = sys.argv[3]
raw = Path(path).read_bytes()
assert path == item["path"]
assert len(raw) == item["bytes"] and sha256(raw).hexdigest() == item["sha256"]
assert subprocess.check_output(["git", "cat-file", "blob", "HEAD:" + path]) == raw
PY
sha256sum -b "$file" | tee "$receipt/proof.sha256"
printf 'OMA_FC=%q bash tools/check.sh %q %q\n' "$formal" "$file" "$receipt/verdict.json" | tee "$receipt/command.txt"
rc=0
OMA_FC="$formal" bash tools/check.sh "$file" "$receipt/verdict.json" > "$receipt/stdout.log" 2>"$receipt/stderr.log" || rc=$?
printf '%d\n' "$rc" | tee "$receipt/exit-code.txt"
cat "$receipt/stdout.log" "$receipt/stderr.log"
if test -s "$receipt/verdict.json"; then cat "$receipt/verdict.json"; fi
test "$rc" -eq 0
python3 -I -c 'import json,sys; a=json.load(open(sys.argv[1])); assert a["file"]==sys.argv[2] and a["verdict"]=="accepted" and (a["theorem"].endswith(".main") if sys.argv[3]=="0" else a["theorem"]=="OMA.solution")' "$receipt/verdict.json" "$file" "$index"
