#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$W9061598_LEAN_BIN"):$PATH"
export LC_ALL=C.UTF-8 LANG=C.UTF-8 PYTHONUTF8=1
test "$(python3 -I -c 'import os;print(os.name)')" = posix
test "$(command -v timeout)" = /usr/bin/timeout
root="$PWD"
original="$root/results/official"
mkdir -p "$original"
file=$(cat "$root/results/paths.txt")
git -C canonical diff --exit-code HEAD
test "$(git -C canonical rev-parse HEAD:tools/check.sh)" = 811104a5e4640936c6756b6af84cebb84c13f9bc
git -C canonical diff --name-status HEAD^ HEAD >"$original/diff.txt"
(cd canonical && python3 -I tools/lint.py "$file" data/catalog.json) >"$original/lint.json"
(cd canonical && sha256sum tools/check.sh tools/lint.py data/catalog.json "$file") >"$original/checksums.txt"
printf 'OMA_FC=%q bash %q %q %q\n' "$root/formal" "$root/canonical/tools/check.sh" "$file" "$original/verdict.json" >"$original/command.txt"
rc=0
(cd canonical && OMA_FC="$root/formal" timeout -k 20s 5400s bash "$root/canonical/tools/check.sh" "$file" "$original/verdict.json") >"$original/checker.stdout" 2>"$original/checker.stderr" || rc=$?
printf '%s\n' "$rc" >"$original/exit.txt"
cat "$original/command.txt" "$original/checker.stdout" "$original/checker.stderr"
if test -s "$original/verdict.json"; then cat "$original/verdict.json"; fi
test "$rc" = 0
python3 -I - "$original/verdict.json" "$file" <<'PY'
import json,re,sys
v=json.load(open(sys.argv[1]))
assert v['file']==sys.argv[2] and v['verdict']=='accepted' and not v.get('errors'),v
assert not re.search(r'\.lean:[0-9]+:[0-9]+: warning:',v.get('log','')),v
PY
