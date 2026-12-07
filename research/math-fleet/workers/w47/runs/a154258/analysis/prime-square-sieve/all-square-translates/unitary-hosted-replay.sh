#!/usr/bin/env bash
set -euo pipefail
packet=$(cd "$1" && pwd)
out=$2
mkdir -p "$out/sources" "$out/compiled" "$out/receipts"
out=$(cd "$out" && pwd)
for module in PrimeSquareGap PrimeTrial BatchTrial PrimeSquareUnitary PrimeSquareUnitaryExample PrimeSquareUnitaryFactors; do
  cp "$packet/$module.lean" "$out/sources/"
done
python3 "$packet/replay_native.py" "$out/sources" "$out/compiled" PrimeSquareUnitaryExample PrimeSquareUnitaryFactors
cp "$out"/compiled/*.receipt.json "$out/receipts/"
python3 - "$out/receipts" <<'PY'
import json,sys
from pathlib import Path
p=Path(sys.argv[1])
for name in ("PrimeSquareUnitary","PrimeSquareUnitaryExample","PrimeSquareUnitaryFactors"):
    rec=json.loads((p/(name+".receipt.json")).read_bytes())
    assert rec["exit"]==0 and rec["stdout"] and "sorryAx" not in rec["stdout"]
    print(rec["stdout"],end="")
PY
