from collections import Counter
from itertools import combinations
from math import prod,isqrt,comb
from pathlib import Path
import json,subprocess,tempfile,hashlib

binary=Path('scan').resolve()
with tempfile.TemporaryDirectory(dir='.') as tmp:
    path=Path(tmp)
    coefficients=sorted(set(range(1,29))|{53,97})
    inputs=sorted(set(range(1,48))|{120,840})
    for name,nums in [('coefficients.txt',coefficients),('inputs.txt',inputs)]:
        (path/name).write_text(''.join(str(i)+'\n' for i in nums))
    run=subprocess.run([str(binary)],cwd=path,capture_output=True,check=True,text=True)
    recovered={tuple(map(int,row.split())) for row in run.stdout.splitlines()}
    direct={(x,a,b,c) for a,b,c in combinations(coefficients,3) for x in inputs
        if (lambda z:isqrt(z)**2==z)((1+a*x)*(1+b*x)*(1+c*x))}
    assert direct==recovered
    assert {(x,1,2,53) for x in (1,8,12,25,840)}<=direct
source={tuple(a):dict(m) for a,m in map(json.loads,open('three.jsonl'))}
fresh=dict((tuple(a),set(x)) for a,x in map(json.loads,open('fresh.jsonl')))
projection=list(map(json.loads,open('projected.jsonl')))
assert len(projection)==len(fresh)==len(set(tuple(p['abc']) for p in projection))
for r in projection:
    a=tuple(r['abc']);assert r['status']=='completed' and int(r['bound'])==10**200
    assert all(y*y==prod(s*x+1 for s in a) for x,y in r['marks'])
    assert set(fresh[a])<=dict(r['marks']).keys()
rows=json.load(open('results.json'));assert sum(int(i)*j for i,j in rows['curve_distribution'].items())==rows['exact']
print(json.dumps({'oracle_tests':comb(len(coefficients),3)*len(inputs),'direct_oracle_squares':len(direct),
    'grid_size':comb(662,3)*19271,'fresh_projections_verified':len(projection),
    'marks_after_projection':Counter(len(r['marks']) for r in projection)},indent=2))
