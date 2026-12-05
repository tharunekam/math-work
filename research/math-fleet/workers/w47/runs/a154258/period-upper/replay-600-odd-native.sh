#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
python - "$work/reduced.json" <<'PY'
import json, pathlib, sys
source=json.loads(pathlib.Path('600-1-input.json').read_text())
certificate=json.loads(pathlib.Path('600-1-conditioned.json').read_text())
assert source['parity']==1 and certificate['parity']==1
assert len(source['core'])==160 and len(certificate['core'])==104
source['core']=[p for p,_ in certificate['core']]
pathlib.Path(sys.argv[1]).write_text(json.dumps(source))
PY
g++ -O3 -std=c++17 check-packed.cpp -o "$work/check"
python pack-core.py "$work/reduced.json" "$work/core.pack"
echo "0f14e9b7232a9a8e3850b2832c2893143702433f74d257b441198241a95edba7  $work/core.pack" | sha256sum -c -
"$work/check" "$work/core.pack" | tee "$work/result.json"
python - "$work/result.json" <<'PY'
import json, pathlib, sys
r=json.loads(pathlib.Path(sys.argv[1]).read_text())
assert r['feasible'] is False and r['samples']==24576 and r['core']==104
PY
