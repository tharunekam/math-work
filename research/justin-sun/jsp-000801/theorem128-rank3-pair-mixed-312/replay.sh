#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ --version | head -1
g++ -std=c++20 -O3 producer.cpp -o /tmp/jsp801-312-producer
g++ -std=c++20 -O3 verifier.cpp -o /tmp/jsp801-312-verifier
/tmp/jsp801-312-producer > producer.tsv &
pid=$!
/tmp/jsp801-312-verifier > verifier.tsv
wait "$pid"
python3 compare.py producer.tsv verifier.tsv
sha256sum producer.cpp verifier.cpp compare.py replay.sh producer.tsv verifier.tsv
