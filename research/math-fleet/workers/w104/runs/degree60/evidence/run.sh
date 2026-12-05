#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
common="$here/../quadratic-census"
if [[ ! -f "$common/tower.hpp" ]]; then common="$here/../family"; fi
mode=${1:-replay}
workdir=$(mktemp -d)
trap 'rm -rf "$workdir"' EXIT
compiler=${CXX:-c++}
flags=(-O3 -std=c++17 -Wall -Wextra -Werror)
"$compiler" "${flags[@]}" -mpclmul "$here/replay60.cpp" -o "$workdir/replay60"
"$compiler" "${flags[@]}" "$common/replay.cpp" -o "$workdir/replay30"
cd "$workdir"
case "$mode" in
  replay)
    for f in base6.csv base10.csv base12.csv base15.csv residual30.tsv final30.csv; do cp "$here/$f" .; done
    for f in slice30 gold4 gold14 inverse0 inverse1; do gzip -dc "$here/$f.csv.gz" > "$f.csv"; done
    ;;
  regenerate)
    "$compiler" "${flags[@]}" "$common/subfield_sieve.cpp" -o subfield
    "$compiler" "${flags[@]}" "$here/two_slice_projection.cpp" -o slice30
    "$compiler" "${flags[@]}" -I"$common" "$here/full_composite.cpp" -o full30
    "$compiler" "${flags[@]}" -mpclmul "$here/slice60.cpp" -o slice60
    for params in '6 0x3' '10 0x9' '12 0x53' '15 0x3'; do read -r k low <<< "$params"; ./subfield "$k" "$low" > "base$k.csv"; done
    ./slice30 15 0x3 base15.csv 6 base6.csv 10 base10.csv > slice30.csv
    python3 "$common/nonstandard.py" 15 slice30.csv > residual30.tsv
    ./full30 15 0x3 residual30.tsv 650000 0 > final30.csv
    python3 "$here/inventory.py" shards.tsv
    ./slice60 shards.tsv 17 0 1 4000 gold4.csv
    ./slice60 shards.tsv 16385 0 1 4000 gold14.csv
    ./slice60 shards.tsv 1073741822 0 2 190000 inverse0.csv
    ./slice60 shards.tsv 1073741822 1 2 190000 inverse1.csv
    ;;
  *) echo 'usage: bash run.sh [replay|regenerate]' >&2; exit 2;;
esac
for params in '6 0x3' '10 0x9' '12 0x53' '15 0x3'; do read -r k low <<< "$params"; python3 "$common/check_base.py" "$k" "$low" "base$k.csv"; done
./replay30 15 0x3 2 slice30.csv
python3 "$here/prerequisite.py" "$workdir"
python3 "$common/check_final.py" 15 0x3 residual30.tsv final30.csv
./replay60 gold4.csv gold14.csv inverse0.csv inverse1.csv
python3 "$here/coverage.py" "$workdir"
python3 "$here/crosscheck.py"
