#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
research=$(dirname "$dir")
python3 "$dir/colliders/check.py" > "$work/colliders.json"
cmp "$dir/colliders/receipt.json" "$work/colliders.json"
if [[ -f "$dir/validation/even.tree.gz" && -f "$dir/validation/odd.tree.gz" ]]; then
    validation="$dir/validation"
else
    validation="$work/validation"
    mkdir "$validation"
    cp "$dir/validation/replay.py" "$validation/replay.py"
    c++ -std=c++17 -O3 "$dir/validation/check97.cpp" -o "$work/check97"
    for parity in 0 1; do
        name=even
        if [[ $parity == 1 ]]; then name=odd; fi
        "$work/check97" "$parity" "$work/weights" > "$work/summary"
        cmp "$dir/validation/$name.json" "$work/summary"
        gzip -n -9 -c < "$work/weights" > "$validation/$name.tree.gz"
    done
fi
python3 "$validation/replay.py" > "$work/independent.json"
cmp "$dir/validation/receipt.json" "$work/independent.json"
python3 "$dir/build_solver.py" "$research/weighted-core.cpp" "$work/base.cpp"
c++ -std=c++17 -O3 "$work/base.cpp" -o "$work/base"
c++ -std=c++17 -O3 "$dir/robust_cover.cpp" -o "$work/robust"
for parity in 0 1; do
    python3 "$dir/make_shifts.py" "$parity" "$work/shifts"
    "$work/base" "$parity" 97 "$((10+2*parity))" 12 100000 "$work/shifts" > "$work/initial.json"
    cmp "$dir/initial-$parity.json" "$work/initial.json"
    "$work/robust" 113 "$parity" 4 16 1200000 "$work/shifts" "$dir/colliders/parity-$parity.tsv" 2200 > "$work/robust.json"
    cmp "$dir/b113-$parity.json" "$work/robust.json"
done
