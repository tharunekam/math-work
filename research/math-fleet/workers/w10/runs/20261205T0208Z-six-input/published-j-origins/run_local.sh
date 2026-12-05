#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python origins.py 1024 32768
python pell.py
python supplement.py
python regular.py > regular.json
python coprime.py > coprime.json
python one_shared.py > one-shared.json
python exceptional.py
python - "$tmp" <<'PY'
import gzip,json,sys
from pathlib import Path
p=Path(sys.argv[1])
rows=json.loads(Path('../published/table.json').read_bytes())
(p/'sources').write_text(''.join(' '.join(map(str,r['abc']))+'\n' for r in rows))
models=set()
for f in ('origins.tsv.gz','one-shared.tsv.gz'):
    with gzip.open(f,'rt') as fp:
        models.update(tuple(map(int,l.split()[2:5])) for l in fp)
(p/'models').write_text(''.join(' '.join(map(str,k))+'\n' for k in sorted(models)))
PY
g++ -O3 -std=c++17 replay_models.cpp -o "$tmp/replay_models"
g++ -O3 -std=c++17 replay_marks.cpp -lgmpxx -lgmp -o "$tmp/replay_marks"
"$tmp/replay_models" < "$tmp/sources" | gzip -n > low-independent.tsv.gz
"$tmp/replay_marks" < "$tmp/models" | gzip -n > mark-independent.tsv.gz
python verify.py > summary.json
