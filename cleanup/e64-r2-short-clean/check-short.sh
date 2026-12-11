#!/usr/bin/env bash
set -euo pipefail
root="$PWD"
worker="$root/harness/research/math-fleet/workers/w9061608/path-stock"
result="$root/result"
status=0
for idx in 0 1 2; do
    bash "$worker/check.sh" "$idx" || status=1
    /usr/bin/python3 -I - "$result/check-$idx/verdict.json" <<'PY' || status=1
import json, re, sys
from pathlib import Path
v = json.loads(Path(sys.argv[1]).read_bytes())
log = v["log"]
assert v["verdict"] == "accepted"
assert "OMA guard: ok" in log
assert not re.search(r"warning:|error:|sorryAx", log), log
reports = re.findall(r"depends on axioms: \[([^\]]*)\]", log, re.S)
assert reports or "does not depend on any axioms" in log
assert all(set(x.strip() for x in a.split(",")) <= {"propext", "Classical.choice", "Quot.sound"} for a in reports), reports
PY
done
exit "$status"
