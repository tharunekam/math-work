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
    primes=sorted(set(primerange(2,100))|set(allowed)|set(q for a in abc for q in factorint(a)))
    signature={p:[0]+[1 if pow(v,(p-1)//2,p)==1 else -1 for v in range(1,p)] for p in primes if 2<p<=97}
    @lru_cache(maxsize=6000)
    def early(p,cs):
        if p==2:return necessary(2,abc,cs)
        return any(all((value:=signature[p][(1+a*x)%p])==0 or value==d for a,d in zip(abc,cs)) for x in range(p))
    kept=[0]*len(primes);cs=[];total=prod(len(r)+1 for r in allowed.values());checked=0
    for v in product(*[[None]+rows for rows in allowed.values()]):
        d=[1,1,1]
        for p,pair in zip(allowed,v):
            if pair is not None:
                for i in pair:d[i]*=p
        checked+=1
        for i,p in enumerate(primes):
            if p==2:
                key=tuple((z%8 if z%2 else z%16) for z in d)
                ok=early(p,key)
            elif p<=97:ok=early(p,tuple(signature[p][z%p] for z in d))
            else:ok=necessary(p,abc,d)
            if not ok:break
            kept[i]+=1
        else:cs.append(tuple(d))
    assert checked==total and len(set(cs))==len(cs)
    stages=[['pair_support',total]]+[[p,n] for p,n in zip(primes,kept)]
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
