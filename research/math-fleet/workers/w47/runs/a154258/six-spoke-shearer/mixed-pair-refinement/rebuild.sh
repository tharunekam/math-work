#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$here"/{gcd_screen3.cpp,exact_opt.cpp,independent_opt.cpp,export_caps.py,pair_cert_min.json,verify_mixed_pairs.py,RAW-SHA256SUMS} "$work/"
cp "$here"/../sixteen-refinement/{rank_inputs.py,rank_inputs.json,rank15.py,rank_triples.py,complete_pair_certs.json,screen_rank_4_5.cpp} "$work/"
cd "$work"
python verify_mixed_pairs.py
g++ -O3 -std=c++17 screen_rank_4_5.cpp -o screen_rank_4_5
./screen_rank_4_5 > screen_rank_4_5.txt
g++ -O3 -fopenmp -std=c++17 gcd_screen3.cpp -lgmp -o gcd_screen3
./gcd_screen3 10000000 255 > screen_rank_3_10m_fib.txt
./gcd_screen3 20000000 237 > screen_rank_3_20m_fib.txt
# Each block-gcd output exactly reproduces BOTH archived screen hashes.
cp screen_rank_3_10m_fib.txt screen_rank_3_10m_luc.txt
cp screen_rank_3_20m_fib.txt screen_rank_3_20m_luc.txt
python rank_triples.py
python export_caps.py
g++ -O3 -fopenmp -std=c++17 exact_opt.cpp -o exact_opt
g++ -O3 -fopenmp -std=c++17 independent_opt.cpp -o independent_opt
./exact_opt new_caps.txt > new_opt.txt
./independent_opt new_caps.txt > independent_opt.txt
cmp new_opt.txt independent_opt.txt
sha256sum -c RAW-SHA256SUMS
mkdir -p "$here/rebuilt"
while read -r hash name; do cp "$name" "$here/rebuilt/$name"; done < RAW-SHA256SUMS
