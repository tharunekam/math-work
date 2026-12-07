#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
unset OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE
base="$PWD"
out="$base/result"
formal="$base/formal"
canonical="$base/canonical"
file="$(python3 -I -c 'import json; print(json.load(open("result/stage.json"))["staged"][-1]["path"])')"
cd "$canonical"
python3 -I tools/lint.py "$file" data/catalog.json > "$out/lint.json"
printf 'cd %q && OMA_FC=%q timeout -k 20 4000 bash %q %q %q\n' "$canonical" "$formal" "$canonical/tools/check.sh" "$file" "$out/verdict.json" > "$out/command.txt"
run_stock() {
  local status=0
  OMA_FC="$formal" timeout -k 20 4000 bash "$canonical/tools/check.sh" "$file" "$out/verdict.json" > "$out/checker.stdout" 2> "$out/checker.stderr" || status=$?
  printf '%s\n' "$status" > "$out/checker.exit"
}
run_stock
if python3 -I - "$out" <<'PY'
from pathlib import Path
import json, re, sys
out = Path(sys.argv[1])
if not (out / "verdict.json").is_file():
    sys.exit(1)
v = json.loads((out / "verdict.json").read_bytes())
time = re.search(r"\bbuild=([0-9.]+)", (out / "checker.stderr").read_text())
retry = ((out / "checker.exit").read_text().strip() == "2" and v.get("verdict") == "fault"
         and v.get("reason", "").startswith("could not build imported module ")
         and time is not None and float(time[1]) >= 1190)
sys.exit(0 if retry else 1)
PY
then
  mkdir "$out/cold-build-attempt"
  cp "$out"/{verdict.json,checker.exit,checker.stdout,checker.stderr,command.txt} "$out/cold-build-attempt/"
  run_stock
fi
cat "$out/checker.stderr"
if test -f "$out/verdict.json"; then
  cat "$out/verdict.json"
fi
test "$(cat "$out/checker.exit")" = 0
python3 -I - "$out/verdict.json" <<'PY'
import json, sys
v = json.load(open(sys.argv[1]))
assert v.get("verdict") == "accepted", v
assert not v.get("errors"), v
PY
