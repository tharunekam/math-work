#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 screen_rank_4_5.cpp -o screen_rank_4_5
./screen_rank_4_5 > screen_rank_4_5.txt
./screen_rank_4_5 2000000 lucas > screen_rank_independent.txt
cmp screen_rank_4_5.txt screen_rank_independent.txt
echo '166ffcf914f46e360774d568c48e00270cc086a6961dc566399c80d9e3744572  screen_rank_4_5.txt' | sha256sum -c -
python full_shearer_relax.py > final_shearer.log
echo 'd778bd1a0ef481abebd6ac251ea97d9712b3ae3cb7c80eaf4d1e1786b83182bb  full_shearer_relax_receipt.json' | sha256sum -c -
python independent15.py > independent15.log
echo 'a63cea1ce6108068ed137a6019e34ae15e1c8d3e0cc5ab63c3c6057859f2d8d2  independent15.log' | sha256sum -c -
cat independent15.log
