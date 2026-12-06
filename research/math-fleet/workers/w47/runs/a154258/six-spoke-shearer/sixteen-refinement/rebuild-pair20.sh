#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 screen_pairs.cpp -o screen_pairs
./screen_pairs 20000000 > pairs20_fib.txt
./screen_pairs 20000000 lucas > pairs20_luc.txt
cmp pairs20_fib.txt pairs20_luc.txt
cmp pairs20_fib.txt pair20-screen-reference.txt
python pair20_refine.py
