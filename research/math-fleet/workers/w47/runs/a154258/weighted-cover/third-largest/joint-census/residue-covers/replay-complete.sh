#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${1:?supply the W47 runs/a154258 source directory}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for parity in 0 1; do
  python "$here/verify-663.py" --source-root "$root" --exceptional "$here/pisano-spectrum-six.json" --output "$out" --parity "$parity" --build-only
done
cd "$out"
echo '13f08280131438714ed49119505e7faf677817d4f3d803ec291be725b27efa19  point663-0.pack' | sha256sum -c -
echo 'b01753bce4fe6d256d13a1b74de4a0b73f629c4bb0737c8d4d0142c1ffc76b0e  point663-1.pack' | sha256sum -c -
echo 'b9c403ca635cd864be72589dd856f393ee5fa2129f39d46915a25c28bc3e7eae  point663-0.tsv' | sha256sum -c -
echo '144d9f616c059b75c14cf860c6f73ffdfab7652a14ccda394e023ed973f3d253  point663-1.tsv' | sha256sum -c -
c++ -O3 -std=c++17 "$here/weighted-proof.cpp" -o weighted-check
c++ -O3 -std=c++17 "$root/period-upper/check-packed.cpp" -o odd-check
./odd-check point663-1.pack > odd.json
cat odd.json
for label in 0 1 2; do
  ./weighted-check point663-0.pack "$label" "fresh-$label.log" > "even-$label.json"
  cat "even-$label.json"
done
python - <<'PY'
import json
from pathlib import Path

odd = json.loads(Path('odd.json').read_text())
assert odd['samples'] == 24576 and odd['core'] == 108 and odd['feasible'] is False
for label in range(3):
    result = json.loads(Path(f'even-{label}.json').read_text())
    assert result['first_label'] == label and result['uncoverable'] is True
    assert result['resumed'] == 0
print('Both parities verified.')
PY
