#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$W402_LEAN_BIN"):$PATH"
export LC_ALL=C.UTF-8
export LANG=C.UTF-8
export PYTHONUTF8=1
test "$(python3 -I -c 'import os; print(os.name)')" = posix
python3 -I -c 'from pathlib import Path; import sys; assert Path(sys.argv[1]).is_file()' "$PWD/canonical/tools/check.sh"
mkdir -p result canonical/proofs canonical/reductions
uname -a > result/platform.txt
type -a bash python3 timeout lean lake > result/executables.txt
test "$(git -C evidence rev-parse HEAD)" = "$GITHUB_SHA"
test "$(git -C canonical rev-parse HEAD)" = "$CANONICAL"
test "$(git -C canonical rev-parse HEAD:tools/check.sh)" = 86418813a1ec40ac6f59c89920c7201c5788af1a
test "$(git -C canonical rev-parse HEAD:reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.lean)" = 7c55faf79af5b591424c4fc75a9463b59bb2ccfa
test "$(git -C formal rev-parse HEAD)" = "$FORMAL"
(cd packet/files && sha256sum --check ../sha256.txt)
cp -a packet/files/reductions/. canonical/reductions/
cp -a packet/files/proofs/. canonical/proofs/
printf '%s\n' "$CANONICAL" "$FORMAL" "$MATHLIB" "$GITHUB_SHA" > result/revisions.txt
cp packet/sha256.txt result/source-sha256.txt
cp packet/pilot.txt result/selection.txt
(cd formal && lean --version) | tee result/lean-version.txt
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 result/lean-version.txt
(cd formal && lake exe cache get) >result/cache.log 2>&1
test "$(git -C formal/.lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB"
while IFS= read -r file; do
  test -n "$file" || continue
  tag=$(basename "$file" .lean)
  verdict="$PWD/result/$tag-verdict.json"
  log="$PWD/result/$tag-checker.log"
  python3 -I - "$PWD/canonical/tools/check.sh" "$file" "$verdict" "$PWD/formal" > "result/$tag-command.json" <<'PY'
import json
import sys
print(json.dumps({"arguments": ["bash", *sys.argv[1:4]], "OMA_FC": sys.argv[4],
                  "platform": "native Windows x86_64, MSYS2 POSIX Bash and Python", "inner_checker": "canonical tools/check.sh"}, indent=2))
PY
  rc=0
  OMA_FC="$PWD/formal" timeout -k 20 6800 bash "$PWD/canonical/tools/check.sh" "$file" "$verdict" >"$log" 2>&1 || rc=$?
  cat "$log"
  printf '%s\n' "$rc" > "result/$tag-checker.exit"
  if test -f "$verdict"; then cat "$verdict"; fi
  if test "$rc" != 0; then exit "$rc"; fi
  python3 -I - "$verdict" "$file" <<'PY'
import json
import sys
from pathlib import Path
receipt = json.loads(Path(sys.argv[1]).read_bytes())
if receipt.get("file") != sys.argv[2] or receipt.get("verdict") != "accepted":
    raise SystemExit("The canonical checker did not accept the assigned file.")
PY
done < result/selection.txt
