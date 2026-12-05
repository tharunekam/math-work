#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
common=$src/../quadratic-census
workdir=$(realpath -m "$1")
mkdir -p "$workdir"
cd "$workdir"
compile() { c++ -O3 -std=c++17 -Wall -Wextra -Werror "$@"; }
compile "$common/subfield_sieve.cpp" -o subfield
compile "$src/two_slice_projection.cpp" -o slice30
compile -I"$common" "$src/full_composite.cpp" -o full30
compile "$common/replay.cpp" -o replay30
compile -mpclmul "$src/slice60.cpp" -o slice60
compile -mpclmul "$src/replay60.cpp" -o replay60
for spec in '6 0x3' '10 0x9' '12 0x53' '15 0x3'; do
  read -r n poly <<< "$spec"
  ./subfield "$n" "$poly" > "base$n.csv"
  python3 "$common/check_base.py" "$n" "$poly" "base$n.csv"
done
./slice30 15 0x3 base15.csv 10 base10.csv 6 base6.csv > slice30.csv
./replay30 15 0x3 2 slice30.csv
python3 "$common/nonstandard.py" 15 slice30.csv > residual30.tsv
./full30 15 0x3 residual30.tsv 650000 0 > final30.csv
python3 "$common/check_final.py" 15 0x3 residual30.tsv final30.csv
python3 "$src/inventory.py" shards.tsv
./slice60 shards.tsv 17 0 1 4000 gold4.csv
./slice60 shards.tsv 16385 0 1 4000 gold14.csv
./slice60 shards.tsv 1073741822 0 2 190000 inverse0.csv
./slice60 shards.tsv 1073741822 1 2 190000 inverse1.csv
./replay60 gold4.csv gold14.csv inverse0.csv inverse1.csv
python3 "$src/coverage.py"
python3 "$src/crosscheck.py"
python3 "$src/package.py" .
