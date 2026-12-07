#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$1"
k="$2"
case "$p:$k" in 1:2|1:4|1:6|1:8|1:10|1:12|3:2|3:4|3:8|3:10) ;; *) exit 2;; esac
g++ --version | head -1
g++ -std=c++20 -O3 -DP="$p" -DK="$k" producer.cpp -o /tmp/jsp801-producer
g++ -std=c++20 -O3 -DP="$p" -DK="$k" verifier.cpp -o /tmp/jsp801-verifier
/tmp/jsp801-producer > producer.tsv &
pid=$!
/tmp/jsp801-verifier > verifier.tsv
wait "$pid"
python3 compare.py "$p" "$k" producer.tsv verifier.tsv
sha256sum producer.cpp verifier.cpp compare.py replay.sh producer.tsv verifier.tsv
