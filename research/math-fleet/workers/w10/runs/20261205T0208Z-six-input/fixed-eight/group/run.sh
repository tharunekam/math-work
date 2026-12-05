#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 group.cpp -lgmpxx -lgmp -o group.run
python - <<'PY'
import json
from pathlib import Path
rows=[json.loads(s) for s in Path('../small.jsonl').read_text().splitlines()]
with open('input.tsv','w') as f:
    for row in rows:print(row['t'],5,0,*row['marks'],file=f)
with open('control.tsv','w') as f:
    for row in rows:
        if row['t']==3771:print(row['t'],6,0,*row['marks'],666,file=f)
PY
./group.run 7 < input.tsv > all-L7.jsonl
./group.run 13 < control.tsv > control-L13.jsonl
python halves.py
./group.run 6 scaled < all-division.tsv > extended-L6.jsonl
./group.run 9 scaled < control-division.tsv > extended-control-L9.jsonl
python audit.py
