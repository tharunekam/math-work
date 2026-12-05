#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
src="$here/../quadratic-census"
out="${1:?pass an output directory}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
for name in subfield_sieve two_slice replay norm_collision; do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "$src/$name.cpp" -o "$out/$name"
done
"$out/subfield_sieve" 18 0x81 >"$out/base.csv"
python3 "$src/check_base.py" 18 0x81 "$out/base.csv"
"$out/two_slice" 18 0x81 "$out/base.csv" >"$out/slice.csv"
"$out/replay" 18 0x81 7 "$out/slice.csv"
python3 "$src/nonstandard.py" 18 "$out/slice.csv" >"$out/residual.tsv"
"$out/norm_collision" 18 0x81 "$out/residual.tsv" >"$out/final.csv"
python3 "$src/check_final.py" 18 0x81 "$out/residual.tsv" "$out/final.csv"
python3 - "$here/RESULT.json" "$out" <<'PY'
import hashlib, json, sys
from pathlib import Path
result = json.loads(Path(sys.argv[1]).read_text())
for name, expected in result["sha256"].items():
    actual = hashlib.sha256((Path(sys.argv[2]) / name).read_bytes()).hexdigest()
    if actual != expected:
        raise ValueError(f"incorrect replay for {name}")
    print(actual, name)
PY
