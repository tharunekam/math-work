#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ --version | head -1
g++ -std=c++20 -O3 producer.cpp -o /tmp/jsp801-mixed-producer
g++ -std=c++20 -O3 verifier.cpp -o /tmp/jsp801-mixed-verifier
/tmp/jsp801-mixed-producer > producer.tsv
/tmp/jsp801-mixed-verifier > verifier.tsv
python3 compare.py producer.tsv verifier.tsv
sha256sum producer.cpp verifier.cpp compare.py replay.sh producer.tsv verifier.tsv
