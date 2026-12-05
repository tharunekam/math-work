#!/bin/sh
# Run from this directory. The sibling packet provides the shared search routines.
set -eu
here=$(pwd)
previous=$(cd ../sadowski-index && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
cp "$previous/replay.py" "$previous/lift.py" "$here/close.py" "$here/check_lift.py" "$work"
cd "$work"
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion "$previous/verify.cpp" -o verify
python "$previous/sieve.py" --x-limit 1000000 --seed 4 --output seed-4.json
python "$previous/sieve.py" --x-limit 1000000 --seed 47 --output seed-47.json
python replay.py ./verify > replay.log
python lift.py --max-period 800 --prime-bound 300000 --output lift-strong.json
python close.py > close.log
python check_lift.py > check-lift.log
for f in seed-4.json seed-47.json replay.log singleton-certificates.json height-models.json close.log check-lift.log
do
    cmp "$f" "$here/$f"
done
echo 'All fifteen occurrences and all-height bounds reproduced.'
