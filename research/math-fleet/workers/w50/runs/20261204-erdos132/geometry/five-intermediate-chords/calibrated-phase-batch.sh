set -euo pipefail
: "${OUTDIR:?Set OUTDIR to the calibration projection directory}"
mkdir -p "$OUTDIR"
for key in "$@"; do
  read -r chart a b < <(python3 - "$key" <<'PY'
import json,sys
d=json.load(open('ap-calibrated-inventory.json'))[int(sys.argv[1])]
assert d['allowed']
print(d['chart'],*d['merge'])
PY
)
  if [[ ! -s "$OUTDIR/$key.json" ]]; then
    node --max-old-space-size=160 export-four-spokes.js "$chart" "$a" "$b" |
      python3 project-four-spokes.py "$chart" "$a" "$b" > "$OUTDIR/$key.tmp"
    mv "$OUTDIR/$key.tmp" "$OUTDIR/$key.json"
  fi
done
