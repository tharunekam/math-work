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
contract="$area/capacity-r2-h3/contract.json"
mkdir -p "$output"
cp result/platform.json "$output/"
row() {
  python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["files"][sys.argv[2]][sys.argv[3]])' "$contract" "$1" "$2"
}
python3 -I - "$canonical" "$contract" "$member" <<'PY'
import hashlib, json, pathlib, subprocess, sys
canonical = pathlib.Path(sys.argv[1])
contract = json.loads(pathlib.Path(sys.argv[2]).read_bytes())
rows = [contract["files"][x] for x in ("parent", "catalogue")]
allowed = {entry["file"]: entry["sha256"] for entry in rows} if sys.argv[3] == "capacity" else {}
status = subprocess.check_output(["git", "-C", str(canonical), "status", "--porcelain=v1", "-z", "--untracked-files=all"]).decode().split("\0")
for row in filter(None, status):
    if not row.startswith("?? ") or row[3:] not in allowed:
        raise ValueError("Unexpected prior staging: " + row)
    if hashlib.sha256((canonical / row[3:]).read_bytes()).hexdigest() != allowed[row[3:]]:
        raise ValueError("Unexpected staged bytes: " + row[3:])
PY
for key in parent catalogue "$member"; do
  candidate="$(row "$key" file)"
  mkdir -p "$canonical/$(dirname "$candidate")"
  cp "$area/$candidate" "$canonical/$candidate"
  printf '%s  %s\n' "$(row "$key" sha256)" "$canonical/$candidate" | sha256sum -c -
done
file="$(row "$member" file)"
git -C "$canonical" rev-parse HEAD > "$output/canonical.txt"
git -C worker rev-parse HEAD > "$output/producer.txt"
git -C "$canonical" status --porcelain --untracked-files=all > "$output/staged-files.txt"
(cd "$canonical" && python3 -I tools/lint.py "$file" data/catalog.json) > "$output/lint.json"
printf 'OMA_FC=%q timeout -k 20 3900 bash %q %q %q\n' "$formal" "$canonical/tools/check.sh" "$file" "$output/verdict.json" > "$output/command.txt"
run_checker() {
  local rc=0
  (cd "$canonical" && OMA_FC="$formal" timeout -k 20 3900 bash "$canonical/tools/check.sh" "$file" "$output/verdict.json") > "$output/checker.stdout" 2> "$output/checker.stderr" || rc=$?
  printf '%d\n' "$rc" > "$output/checker.exit"
}
run_checker
if python3 -I - "$output" <<'PY'
import json,pathlib,re,sys
out=pathlib.Path(sys.argv[1])
if not (out/'verdict.json').is_file():
    sys.exit(1)
verdict=json.loads((out/'verdict.json').read_bytes())
timing=re.search(r'\bbuild=([0-9.]+)',(out/'checker.stderr').read_text())
retry=(out/'checker.exit').read_text().strip()=='2' and verdict.get('verdict')=='fault' and verdict.get('reason','').startswith('could not build imported module ') and timing is not None and float(timing.group(1))>=1190
sys.exit(0 if retry else 1)
PY
then
  mkdir -p "$output/first-attempt"
  for name in checker.stdout checker.stderr checker.exit verdict.json command.txt; do
    cp "$output/$name" "$output/first-attempt/$name"
  done
  run_checker
fi
rc="$(cat "$output/checker.exit")"
cat "$output/checker.stdout"
cat "$output/checker.stderr" >&2
python3 -I - "$output" <<'PY'
import base64,hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1])
for name in ('verdict.json','lint.json','command.txt','checker.stdout','checker.stderr','checker.exit','platform.json'):
    f=p/name
    if not f.is_file(): continue
    b=f.read_bytes()
    print('W382_CLEAN_FILE '+json.dumps(dict(member=p.name,name=name,bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),
                                           base64=base64.b64encode(b).decode('ascii'))),flush=True)
PY
test "$rc" = 0
python3 -I - "$output" "$contract" "$member" <<'PY'
import json,pathlib,re,sys
out=pathlib.Path(sys.argv[1]); expected=json.load(open(sys.argv[2]))['files'][sys.argv[3]]
for name in ['lint','verdict']:
    d=json.loads((out/(name+'.json')).read_bytes())
    if not d['ok'] or d['errors'] or any(d[k]!=expected[k] for k in ('file','target','type','theorem')): raise ValueError(d)
    if name=='verdict':
        if d['verdict'] != 'accepted' or d.get('reason') != 'kernel accepted; axioms within propext, Classical.choice, Quot.sound': raise ValueError(d)
        diagnostics = {'log_truncated': len(d['log']) >= 6000,
                       'warnings': bool(re.search(r'(?m)^.*:\d+:\d+: warning:', d['log']))}
        (out/'diagnostics.json').write_text(json.dumps(diagnostics)+'\n',encoding='utf-8')
print('The original checker accepted the exact target.')
PY
