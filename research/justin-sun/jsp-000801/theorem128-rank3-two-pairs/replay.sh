#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shards=${1:-4}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ --version | head -1
python3 --version
sha256sum twopair.cpp verify_twopair.cpp
g++ -O3 -std=c++20 twopair.cpp -o "$work/producer"
g++ -O3 -std=c++20 verify_twopair.cpp -o "$work/verifier"
for impl in producer verifier; do
  pids=()
  for ((i=0;i<shards;i++)); do
    "$work/$impl" "$shards" "$i" > "$work/$impl.$i.tsv" &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
done
python3 - "$work" <<'PY'
import pathlib,re,sys,hashlib,json
from collections import Counter
work=pathlib.Path(sys.argv[1])
out={}
for name in ('producer','verifier'):
    lines=[l for p in work.glob(name+'.*.tsv') for l in p.read_text().splitlines()]
    lines.sort(key=lambda l:tuple(map(int,l.split()[:4])))
    assert len(lines)==357 and len({tuple(l.split()[:4]) for l in lines})==357
    count=Counter('degenerate' if 'degenerate' in l else 'covered' if 'covered' in l else 'excluded' if 'hit=0' in l else 'survivor' for l in lines)
    assert count=={'degenerate':17,'covered':18,'excluded':322},count
    nums={k:sum(int(l.split(k+'=')[1].split()[0]) for l in lines if k+'=' in l) for k in ('edges','triples','forbidden','nodes')}
    assert (nums['edges'],nums['triples'],nums['forbidden'])==(1843448,26271784,6055246)
    digest=hashlib.sha256(('\n'.join(lines)+'\n').encode()).hexdigest()
    print(json.dumps({'implementation':name,'counts':dict(count),'totals':nums,'sha256':digest},sort_keys=True))
    out[name]=[re.sub(r' nodes=\d+','',l) for l in lines]
assert out['producer']==out['verifier']
print('all 357 per-case comparisons agree; no survivors')
PY
