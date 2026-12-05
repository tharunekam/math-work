#!/bin/sh
# Invoke with `sh verify.sh` from the directory containing census.cpp.
set -eu
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
flags='-std=c++17 -O3 -Wall -Wextra -Wconversion -Wshadow'
g++ $flags census.cpp -o "$build/census"
g++ $flags selftest.cpp -o "$build/selftest"
"$build/selftest" > "$build/selftest.log"
"$build/census" 24 20 > "$build/small.tsv" 2> "$build/small-counts.tsv"
python3 oracle.py 24 20 "$build/small.tsv" --counts "$build/small-counts.tsv" --small > "$build/oracle-small.log"
"$build/census" 100000 20000 > "$build/witnesses-100000-20000.tsv" 2> "$build/census-counts.tsv"
python3 oracle.py 100000 20000 "$build/witnesses-100000-20000.tsv" --counts "$build/census-counts.tsv" > "$build/oracle-full.log"
for f in selftest.log oracle-small.log witnesses-100000-20000.tsv census-counts.tsv oracle-full.log
do
    cmp "$f" "$build/$f"
done
echo 'Census, exact candidate counts and independent checks reproduced.'
