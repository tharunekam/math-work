#!/usr/bin/env bash
# Run from the W128 checkout with the pinned Lean compiler first on PATH.
set -euo pipefail
worker=$(cd "$(dirname "$0")/../.." && pwd)
builddir=$(mktemp -d)
trap 'rm -rf "$builddir"' EXIT
lean --version | rg 'version 4\.33\.1'
python3 "$worker/frontier/shard.py" 32 18 "$builddir" --generator-dir "$worker/cert" --chunk 96 --group 2
cp "$worker/IntervalSearch.lean" "$worker/Verified18.lean" "$worker/cert/"{PackingCheck,Certified24,Certified30}.lean "$worker/frontier/Partition.lean" "$worker/adaptive/"{AffineCover,VerifiedBank,Dual51Row}.lean "$worker/verification/interval51/Global51.lean" "$builddir/"
cd "$builddir"
export LEAN_PATH=.
for n in IntervalSearch Verified18 PackingCheck Certified24 Certified30 Partition AffineCover VerifiedBank Dual51Row; do
  lean -j1 -o "$n.olean" "$n.lean"
  test -s "$n.olean"
done
for f in Part32x*.lean; do
  lean -j1 -o "${f%.lean}.olean" "$f"
  test -s "${f%.lean}.olean"
done
for n in Bound32 Global51; do
  lean -j1 -o "$n.olean" "$n.lean" | tee "$n.log"
  test -s "$n.olean"
done
python3 - <<'PYTHON'
from pathlib import Path
import re
for filename, theorem in [('Bound32.log','FourTermInterval.Sharded32.bound'),('Global51.log','FourTermInterval.upper90_le51')]:
    output=Path(filename).read_text()
    match=re.search(re.escape("'"+theorem+"' depends on axioms:")+r"\s*\[([^]]*)\]",output)
    assert match, theorem
    axioms={a.strip() for a in match[1].split(',') if a.strip()}
    assert axioms <= {'propext','Quot.sound','Classical.choice'}, axioms
PYTHON
