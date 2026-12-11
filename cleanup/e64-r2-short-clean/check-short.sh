#!/usr/bin/env bash
set -euo pipefail
root="$PWD"
worker="$root/harness/research/math-fleet/workers/w9061608/path-stock"
result="$root/result"
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
printf 'MSYS shell=%s timeout=%s python=%s\n' "$BASH" "$(command -v timeout)" "$(command -v python3)"
status=0
for idx in 0 1 2; do
    # Do not resolve bash through the inherited Windows/Git PATH.
    # Match the MSYS interpreter that passed the previous stock run.
    if /usr/bin/bash --noprofile --norc -x "$worker/check.sh" "$idx" >"$result/check-$idx-driver.log" 2>&1; then
        cat "$result/check-$idx-driver.log"
    else
        rc=$?
        cat "$result/check-$idx-driver.log"
        printf 'stock driver %s exit=%s\n' "$idx" "$rc" >&2
        status=1
    fi
    if ! test -s "$result/check-$idx/verdict.json"; then
        printf 'Missing stock verdict for %s; inspect driver trace\n' "$idx" >&2
        status=1
        continue
    fi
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
