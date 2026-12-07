#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$W382_LEAN_BIN"):$PATH"
export LC_ALL=C.UTF-8 LANG=C.UTF-8 PYTHONUTF8=1
unset OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(command -v timeout)" = /usr/bin/timeout
member="$1"
area="$PWD/worker/research/math-fleet/workers/w382/finset-package"
canonical="$PWD/canonical"
formal="$PWD/formal"
output="$PWD/result/$member"
contract="$area/windows/contract.json"
mkdir -p "$output"
cp result/platform.json "$output/"
row() {
  python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["files"][sys.argv[2]][sys.argv[3]])' "$contract" "$1" "$2"
}
stage() {
  local path
  path="$(row "$1" file)"
  mkdir -p "$canonical/$(dirname "$path")"
  cp "$area/$path" "$canonical/$path"
  printf '%s  %s\n' "$(row "$1" sha256)" "$canonical/$path" | sha256sum -c -
}
for name in whole-interval dense-half half-capacity extremal-continuation; do
  path="$(row "$name" file)"
  if test -e "$canonical/$path"; then
    printf '%s  %s\n' "$(row "$name" sha256)" "$canonical/$path" | sha256sum -c -
    rm "$canonical/$path"
  fi
done
test -z "$(git -C "$canonical" status --porcelain --untracked-files=all)"
test "$member" = whole-interval || stage whole-interval
case "$member" in half-capacity|extremal-continuation) stage dense-half ;; esac
stage "$member"
file="$(row "$member" file)"
git -C "$canonical" rev-parse HEAD > "$output/canonical.txt"
git -C worker rev-parse HEAD > "$output/producer.txt"
git -C "$canonical" status --porcelain --untracked-files=all > "$output/staged-files.txt"
(cd "$canonical" && python3 -I tools/lint.py "$file" data/catalog.json) > "$output/lint.json"
printf 'OMA_FC=%q timeout -k 20 3900 bash %q %q %q\n' "$formal" "$canonical/tools/check.sh" "$file" "$output/verdict.json" > "$output/command.txt"
rc=0
(cd "$canonical" && OMA_FC="$formal" timeout -k 20 3900 bash "$canonical/tools/check.sh" "$file" "$output/verdict.json") > "$output/checker.stdout" 2> "$output/checker.stderr" || rc=$?
printf '%d\n' "$rc" > "$output/checker.exit"
cat "$output/checker.stdout"
cat "$output/checker.stderr" >&2
test "$rc" = 0
python3 -I - "$output" "$contract" "$member" <<'PY'
import json,pathlib,re,sys
out=pathlib.Path(sys.argv[1]); expected=json.load(open(sys.argv[2]))['files'][sys.argv[3]]
for name in ['lint','verdict']:
    d=json.loads((out/(name+'.json')).read_bytes())
    if not d['ok'] or d['errors'] or any(d[k]!=expected[k] for k in ('file','target','type','theorem')): raise ValueError(d)
    if name=='verdict':
        if d['verdict']!='accepted' or len(d['log'])>=6000 or re.search(r'(?m)^.*:\d+:\d+: (?:warning|error):', d['log']): raise ValueError(d)
print('Accepted exact target with a complete, clean Lean diagnostic log')
PY
