"""Elementary complete squareclass supersets from pairwise coefficient differences."""
from itertools import combinations,product
from pathlib import Path
from math import prod
from functools import lru_cache
from sympy import factorint,primerange
import json,sys
from integral_classes import necessary
root=Path(__file__).resolve().parent
@lru_cache(maxsize=100000)
def squares(d,m):
    return frozenset(d*i*i%m for i in range(m))
def run(t):
    abc=(1,12*t+7,12*t*t+19*t+8); pairs=list(combinations(range(3),2))
    allowed={}
    for i,j in pairs:
        for p in factorint(abc[j]-abc[i]):
            if abc[i]%p:allowed.setdefault(p,[]).append((i,j))
    cs=[]
    for v in product(*[[None]+rows for rows in allowed.values()]):
        d=[1,1,1]
        for p,pair in zip(allowed,v):
            if pair is not None:
                for i in pair:d[i]*=p
        cs.append(tuple(d))
    assert len(set(cs))==len(cs)
    stages=[['pair_support',len(cs)]]
    for p in sorted(set(primerange(2,100))|set(allowed)|set(q for a in abc for q in factorint(a))):
        cs=[d for d in cs if necessary(p,abc,d)]
        stages.append([p,len(cs)])
    for m in (9,25,49,121,169,289,361,529,729,2048):
        left=[]
        for d in cs:
            tables=[squares(z%m,m) for z in d]
            if any(all((1+x*a)%m in s for a,s in zip(abc,tables)) for x in range(m)):left.append(d)
        cs=left;stages.append([m,len(cs)])
    exact=next(s['classes'] for s in json.loads((root/'integral-classes.json').read_bytes()) if s['t']==t)
    actual=set(map(tuple,[r['squarefree'] for r in exact]))
    print(t,stages,'additional',len(set(cs)-actual),'virtual',len(actual-set(cs)),flush=True)
    assert set(cs)<=actual or actual<=set(cs)
    out=dict(t=t,abc=abc,choices=[[p,ps] for p,ps in sorted(allowed.items())],stages=stages,classes=sorted(cs),additional=sorted(set(cs)-actual),eliminated=sorted(actual-set(cs)))
    (root/f'elementary-classes-{t}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
    for t in map(int,sys.argv[1:]):run(t)
