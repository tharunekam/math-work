"""Check the exact 19-row projection, 263 assumptions, and ordered unit-propagation proof."""
import json, hashlib, sys
from pathlib import Path
base=Path(__file__).resolve().parent
p=json.loads((base/'plan.json').read_text())
roster=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(roster).hexdigest()=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
G=json.loads(roster)
short=[[int(x) for x in row.split()[:-1]] for row in Path(sys.argv[2]).read_text().splitlines()]
F=[[-a,-(a+d),-(a+2*d)] for d in range(1,139) for a in range(1,279-2*d)]
F += [[a+k*d for k in range(17)] for d in range(1,18) for a in range(1,279-16*d)]
F += [[-(279-2*d),-(279-d)] for d in range(1,140)] + [[-278],[-277],list(range(262,277))]
form=('p cnf 278 21602\n'+''.join(' '.join(map(str,r))+' 0\n' for r in F)).encode()
assert hashlib.sha256(form).hexdigest()==p['original_dimacs_sha256']
assert [F[i-1] for i in p['original_ids']]==p['original_rows']
seed=[short[i] for i in p['short125_indices_used']]+[[-x for x in G[i]] for i in p['remaining_canonical_ids']]
assert seed==p['relative_hypotheses'] and len(seed)==263
rows=p['original_rows']+seed
for q in p['steps']:
    assert q['id']==len(rows)+1
    fixed={-x for x in q['clause']}
    for j,i in enumerate(q['hints']):
        c=rows[i-1];assert not any(x in fixed for x in c)
        missing=[x for x in c if -x not in fixed]
        if j+1==len(q['hints']): assert not missing
        else: assert len(missing)==1; fixed.add(missing[0])
    rows.append(q['clause'])
assert len(p['steps'])==96 and rows[-1]==[]
print('Exact canonical projection: 19 original rows, 122 certified premise indices, 141 historical indices, 96 original-positive steps ending empty.')
