#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$E138_WIN_BIN"):$PATH" LANG=C.UTF-8 LC_ALL=C.UTF-8 PYTHONUTF8=1 LEAN_NUM_THREADS=2
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(command -v timeout)" = /usr/bin/timeout
outroot="$PWD/results"
export OMA_FC="$PWD/formal"
cd canonical
git rev-parse HEAD
git diff --exit-code HEAD
lean --version
rc_all=0
while IFS= read -r file; do
  key=$(basename "$file" .lean)
  out="$outroot/$key"
  mkdir -p "$out"
  printf 'OMA_FC=%s bash tools/check.sh %s %s/verdict.json\n' "$OMA_FC" "$file" "$out" > "$out/command.txt"
  rc=0
  bash tools/check.sh "$file" "$out/verdict.json" > "$out/stock.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" > "$out/exit.txt"
  cat "$out/stock.log"
  if test -s "$out/verdict.json"; then cat "$out/verdict.json"; fi
  if [ "$rc" -ne 0 ] || ! python3 -I - "$out/verdict.json" "$file" <<'PY'
import json,re,sys
v=json.load(open(sys.argv[1],encoding='utf-8'))
assert v.get('verdict')=='accepted' and v['file']==sys.argv[2] and not v.get('errors'),v
assert not re.search(r'[.]lean:[0-9]+:[0-9]+: warning:',v.get('log','')),v
PY
  then rc_all=1; fi
done < "$outroot/paths.txt"
exit "$rc_all"
