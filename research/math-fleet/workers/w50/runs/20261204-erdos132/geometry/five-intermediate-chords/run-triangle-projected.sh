set -euo pipefail
: "${OUTDIR:?Set OUTDIR to the triangle receipt directory}"
mkdir -p "$OUTDIR"
for i in "$@"; do
  if [[ ! -s "$OUTDIR/$i.json" ]]; then
    python3 triangle-real-projection.py "$i" > "$OUTDIR/$i-phase.tmp"
    mv "$OUTDIR/$i-phase.tmp" "$OUTDIR/$i.json"
  fi
  if [[ ! -s "$OUTDIR/fields-$i.json" ]]; then
    python3 triangle-real-projection.py "$i" --export "$OUTDIR/$i.json" |
      node --max-old-space-size=190 triangle-real-fields.js "$OUTDIR/$i.json" > "$OUTDIR/$i-fields.tmp"
    mv "$OUTDIR/$i-fields.tmp" "$OUTDIR/fields-$i.json"
  fi
  python3 triangle-rational-cliques.py "$OUTDIR/fields-$i.json" > "$OUTDIR/$i-cliques.tmp"
  mv "$OUTDIR/$i-cliques.tmp" "$OUTDIR/cliques-$i.json"
done
