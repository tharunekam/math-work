set -euo pipefail
: "${OUTDIR:?Set OUTDIR to the chart output directory}"
for chart in "$@"; do
  phase="$OUTDIR/$chart.json"
  parts="$OUTDIR/pieces-$chart"
  mkdir -p "$parts"
  if [[ ! -s "$phase" ]]; then
    python3 triangle-real-projection.py "$chart" > "$phase.tmp"
    mv "$phase.tmp" "$phase"
  fi
  archive="$parts/observers.zip"
  if [[ ! -s "$archive" ]]; then
    python3 triangle-real-projection.py "$chart" --export "$phase" | python3 triangle-field-bundle.py pack "$archive.tmp"
    mv "$archive.tmp" "$archive"
  fi
  total=$(python3 -c 'import json,sys;print(len(json.load(open(sys.argv[1]))["supports"]))' "$phase")
  step=8
  for ((first=0;first<total;first+=step)); do
    result="$parts/$first.json"
    if [[ -s "$result" ]]; then continue; fi
    spec="$parts/selected.json"
    python3 triangle-field-bundle.py select "$phase" "$spec" "$first" "$((first+step))"
    for retry in 1 2 3; do
      if python3 triangle-field-bundle.py emit "$archive" "$spec" |
        node --max-old-space-size=120 triangle-real-fields.js "$spec" > "$result.tmp"; then
        mv "$result.tmp" "$result"
        break
      fi
    done
    test -s "$result"
  done
  python3 triangle-field-bundle.py join "$phase" "$parts" "$step" "$OUTDIR/fields-$chart.json"
  python3 triangle-rational-cliques.py "$OUTDIR/fields-$chart.json" > "$OUTDIR/cliques-$chart.json"
done
