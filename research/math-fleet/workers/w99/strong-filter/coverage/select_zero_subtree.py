"""Find maximal uninterrupted Strong subtrees within the uncovered next-11 regions."""
import gzip
import json
import math
from pathlib import Path
import sys

root = int(sys.argv[1])
base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent / 'work43/generator'))
from sharp_model_base import Search
from read_next11_slice import load

class ExactSeven(Search):
    def seed(self, p):
        return p % 3 == 2 and p % (2**21) == 1

model = ExactSeven('high', 0, (base.parent / 'work43/generator/SevenArith.snapshot.lean').read_text())
flags = {int(k): int(v) for k, v in (row.split() for row in
         (base / 'zero-strong-results' / f'all-{root}.tsv').read_text().splitlines())}
stack = []
best = {}
counts = {'standalone_verified_numerically': 0, 'internal': 0, 'largest': 0}

def finish():
    item = stack.pop()
    index, x, n, u, v, labels, original = item['row']
    children = item['children']
    ok = (index in flags and flags[index] & 1 and len(children) == len(labels)
          and (n == u or all(c is not None for c in children)))
    if ok and n != u:
        if not labels:
            ok = bool(flags[index] & 4)
        else:
            s, z, opens, _ = model.params(x)
            known = {p for p in x if p >= n}
            interval = model.range_candidates(x, opens, s, n, u)
            ok = all(model.skip(q, known, s, z) or q in labels for q in interval)
    result = None
    if ok:
        if n == u:
            assert not labels
        size = 1 + sum(c['size'] for c in children)
        height = 1 + max((c['height'] for c in children), default=0)
        score = sum(p.bit_length() for p in x) + sum(c['score'] for c in children)
        tree = ['node', str(u), str(v), [[str(q), c['tree']] for q, c in zip(labels, children)]]
        result = dict(id=index, size=size, height=height, score=score, N=str(n), X=list(map(str, x)), tree=tree)
        counts['standalone_verified_numerically'] += 1
        counts['internal'] += int(size > 1)
        counts['largest'] = max(counts['largest'], size)
        if size > 1 and (size not in best or score < best[size]['score']):
            best[size] = result
    if stack:
        stack[-1]['children'].append(result)

for row in load(root):
    while stack and len(stack[-1]['row'][1]) >= len(row[1]):
        finish()
    stack.append({'row': row, 'children': []})
while stack:
    finish()
output={'root':root,'counts':counts,'cheapest_by_size':{str(k):v for k,v in sorted(best.items())}}
(base/'zero-strong-results'/f'subtrees-{root}.json').write_text(json.dumps(output,separators=(',',':'))+'\n')
print(root,counts,[(k,best[k]['id']) for k in sorted(best)[-10:]],flush=True)
