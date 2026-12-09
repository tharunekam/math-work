#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$SEVEN_LEAN_BIN"):$PATH"
export LC_ALL=C.UTF-8 PYTHONUTF8=1
unset OMA_CHECK_GIT_SOURCE
workspace=$PWD
results="$workspace/results"
formal="$workspace/formal"
checker="$workspace/checker"
mkdir -p "$results/proofs"
test "$(command -v timeout)" = /usr/bin/timeout
test "$(python3 -I -c 'import os; print(os.name)')" = posix

cd "$checker"
test "$(git rev-parse HEAD)" = 771fc5de8853852951d2a1b26ec4b7fa485a8211
git switch -c w9061637-seven-msys
test -z "$(git status --porcelain)"
mkdir -p proofs
cp "$workspace/evidence/$PROOF_PACKET/$PROOF" "$PROOF"
echo "98afef58be057cfdf73c1cc4003258ab411eedce9b67a61847c04c3759211d40  $PROOF" | sha256sum -c
cp "$PROOF" "$results/$PROOF"
{
  echo "worker $(git -C "$workspace/evidence" rev-parse HEAD)"
  echo "upstream $(git rev-parse HEAD)"
  git status --short --untracked-files=all
  git hash-object "$PROOF"
  sha256sum "$PROOF"
} | tee "$results/source.txt"
sha256sum tools/check.sh tools/lint.py "$PROOF" > "$results/source-and-checker.sha256"
python3 -I tools/lint.py "$PROOF" data/catalog.json | tee "$results/lint.json"
export OMA_FC="$formal"
echo "OMA_FC=$OMA_FC bash tools/check.sh $PROOF $results/verdict.json" | tee "$results/command.txt"
set +e
bash tools/check.sh "$PROOF" "$results/verdict.json" > "$results/check.stdout" 2> "$results/check.stderr"
checker_status=$?
set -e
echo "$checker_status" | tee "$results/exit-status.txt"
cat "$results/check.stdout" "$results/check.stderr"
cat "$results/verdict.json"
test "$checker_status" -eq 0

cd "$formal"
cp "$checker/$PROOF" OMAStandaloneSeven.lean
cmp OMAStandaloneSeven.lean "$checker/$PROOF"
echo "lake env lean --json OMAStandaloneSeven.lean" | tee "$results/standalone-command.txt"
lean_status=0
lake env lean --json OMAStandaloneSeven.lean > "$results/lean-messages.jsonl" 2> "$results/lean-stderr.txt" || lean_status=$?
echo "Lean exit $lean_status" | tee "$results/standalone-status.txt"
cat "$results/lean-stderr.txt"
python3 -I - "$results/lean-messages.jsonl" "$results/lean-stderr.txt" <<'PY'
import json
from pathlib import Path
import sys

warnings = 0
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.strip():
        continue
    msg = json.loads(line)
    if msg["severity"] in {"warning", "error"}:
        warnings += 1
        print(f'{msg["pos"]["line"]}:{msg["pos"]["column"]}: {msg["severity"]}: {msg["data"]}')
stderr = Path(sys.argv[2]).read_text()
print(f"{warnings} source errors or warnings; {len(stderr)} stderr characters")
sys.exit(bool(warnings or stderr))
PY
test "$lean_status" -eq 0
