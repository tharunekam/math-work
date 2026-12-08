set -euo pipefail
: "${OUTDIR:?Set OUTDIR to the calibration projection directory}"
for key in "$@"; do
  while [[ ! -s "$OUTDIR/$key.json" ]]; do sleep 10; done
  if [[ ! -s "$OUTDIR/fields-$key.json" ]]; then
    node --max-old-space-size=190 four-projected-fields.js "$OUTDIR/$key.json" > "$OUTDIR/fields-$key.tmp"
    mv "$OUTDIR/fields-$key.tmp" "$OUTDIR/fields-$key.json"
  fi
  if [[ ! -s "$OUTDIR/cliques-$key.json" ]]; then
    node --max-old-space-size=190 four-projected-cliques.js "$OUTDIR/fields-$key.json" > "$OUTDIR/cliques-$key.tmp"
    mv "$OUTDIR/cliques-$key.tmp" "$OUTDIR/cliques-$key.json"
  fi
done
