#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 screen_rank_4_5.cpp -o screen_rank_4_5
./screen_rank_4_5 > screen_rank_4_5.txt
./screen_rank_4_5 2000000 lucas > screen_rank_independent.txt
cmp screen_rank_4_5.txt screen_rank_independent.txt
python full_shearer_relax.py > final_shearer.log
g++ -O3 -std=c++17 screen_rank_3.cpp -o screen_rank_3
g++ -O3 -std=c++17 screen_rank_3_target.cpp -o screen_rank_3_target
./screen_rank_3 10000000 > screen_rank_3_10m_fib.txt
./screen_rank_3 10000000 lucas > screen_rank_3_10m_luc.txt
cmp screen_rank_3_10m_fib.txt screen_rank_3_10m_luc.txt
./screen_rank_3_target 20000000 > screen_rank_3_20m_fib.txt
./screen_rank_3_target 20000000 lucas > screen_rank_3_20m_luc.txt
cmp screen_rank_3_20m_fib.txt screen_rank_3_20m_luc.txt
python rank_triples.py
python complement17.py > complement17.log
python independent17.py > independent17.log
sha256sum -c DATA-SHA256SUMS
