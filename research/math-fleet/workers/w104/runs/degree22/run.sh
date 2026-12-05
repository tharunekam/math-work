#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
src="$here/../quadratic-census"
mkdir -p "${1:?provide output directory}"
out="$(cd "$1" && pwd)"
for name in subfield_sieve two_slice replay full_collision; do
  c++ -O3 -std=c++17 "$src/$name.cpp" -o "$out/$name"
done
"$out/subfield_sieve" 11 0x5 > "$out/base11.csv"
python3 "$src/check_base.py" 11 0x5 "$out/base11.csv"
"$out/two_slice" 11 0x5 "$out/base11.csv" > "$out/slice.csv"
"$out/replay" 11 0x5 3 "$out/slice.csv"
python3 "$src/nonstandard.py" 11 "$out/slice.csv" > "$out/residual.tsv"
"$out/full_collision" 11 0x5 "$out/residual.tsv" 95232 0 > "$out/final.csv"
python3 "$src/check_final.py" 11 0x5 "$out/residual.tsv" "$out/final.csv"
python3 "$here/export-base.py" "$out" "$out/base22.csv"
cmp "$out/base22.csv" "$here/../degree44/base22.csv"
python3 - "$here/RESULT.json" "$out" <<'CHECK'
import hashlib, json, pathlib, sys
for name, sha in json.loads(pathlib.Path(sys.argv[1]).read_text())['sha256'].items():
    assert hashlib.sha256((pathlib.Path(sys.argv[2])/name).read_bytes()).hexdigest()==sha, name
CHECK
