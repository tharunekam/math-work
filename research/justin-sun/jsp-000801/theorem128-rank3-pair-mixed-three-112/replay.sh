#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
k="$1"
case "$k" in 2|4|6|8|10|12) ;; *) exit 2;; esac
g++ --version | head -1
g++ -std=c++20 -O3 -DP=1 -DK="$k" producer.cpp -o /tmp/jsp801-producer
g++ -std=c++20 -O3 -DP=1 -DK="$k" verifier.cpp -o /tmp/jsp801-verifier
/tmp/jsp801-producer > producer.tsv &
pid=$!
/tmp/jsp801-verifier > verifier.tsv
wait "$pid"
python3 compare.py "$k" producer.tsv verifier.tsv
sha256sum producer.cpp verifier.cpp compare.py replay.sh producer.tsv verifier.tsv
