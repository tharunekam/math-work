#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-generated}
mkdir -p "$out"
python - "$out" <<'PY'
from argparse import Namespace
from pathlib import Path
import sys
from modulus_cost_dual import run
for r in range(210):
    path=Path(sys.argv[1])/f'{r:03}.json'
    run(Namespace(high=10_000_000,cap=31,slack=199,shift_parity=(1-r)%2,
                  free=','.join(f'{p}={r%p}' for p in (3,5,7)),out=path))
PY
python pack_weights.py "$out" "$out/weights.json.gz"
python verify_shared_cost.py --weights "$out/weights.json.gz" --output "$out/verified.json"
