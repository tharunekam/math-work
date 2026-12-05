"""Test integral p-adic balls with common linear-factor zeros, including very large p."""
from pathlib import Path
from math import prod
from itertools import combinations
from functools import lru_cache
from sympy import factorint
import json,sys
root=Path(__file__).resolve().parent
def sign(n,p):
    v=pow(n%p,(p-1)//2,p);return 1 if v==1 else -1 if v else 0
def possible(A,d,p):
    roots=[i for i,a in enumerate(A) if a%p]
    if any(d[i]%p==0 or sign(d[i],p)<0 for i,a in enumerate(A) if a%p==0):return False
    def node(r,m,n,active):
        if len(active)<=1:return True
        special={}
        for i in active:
            assert (1+A[i]*r)%m==0
            t=(-(1+A[i]*r)//m)*pow(A[i],-1,p)%p
            special.setdefault(t,[]).append(i)
        def passes(i,t):
            val=((1+A[i]*r)//m+A[i]*t)%p
            if not val:return True
            v=int(d[i]%p==0)
            return n%2==v and sign(val*(d[i]//(p**v)),p)>0
        generic=all(n%2==int(d[i]%p==0) for i in active)
        if generic:
            target={}
            for t,group in special.items():
                chars={sign(A[i]*(d[i]//(p if d[i]%p==0 else 1)),p) for i in group}
                if len(chars)!=1:generic=False;break
                target[t]=next(iter(chars))
            if generic:
                if p>97:return True
                if any(t not in special and all(passes(i,t) for i in active) for t in range(p)):return True
        for t,group in special.items():
            if all(passes(i,t) for i in active) and node(r+m*t,m*p,n+1,group):return True
        return False
    return node(0,1,0,roots)
def run(t):
    d=json.loads((root/f'elementary-classes-{t}.json').read_bytes());A=d['abc'];tot=d['classes']
    bad=set(p for i,j in combinations(A,2) for p in factorint(j-i))|set(p for a in A for p in factorint(a))
    out=[]
    for z in tot:
        fail=[p for p in sorted(bad-{2}) if not possible(A,z,p)]
        # Exact square classes at 2 are determined by valuation parity and odd unit modulo eight.
        if not fail:
            for m in (4096,16384):
                sq=[{f*u*u%m for u in range(m)} for f in z]
                if not any(all((1+a*x)%m in s for a,s in zip(A,sq)) for x in range(m)):fail.append(m);break
        out.append([z,fail])
    (root/f'local-tree-{t}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(t,len(tot),sum(not fail for z,fail in out),[(z,p) for z,p in out if p],flush=True)
if __name__=='__main__':
    for t in map(int,sys.argv[1:]):run(t)
