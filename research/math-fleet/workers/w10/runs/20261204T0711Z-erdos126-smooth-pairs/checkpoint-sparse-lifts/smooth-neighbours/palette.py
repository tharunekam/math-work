"""Use a small set of newly allowed supporting primes, with exact subset enumeration."""
from pathlib import Path
from math import gcd
from itertools import combinations
from functools import cache
import json
d=Path(__file__).resolve().parent
@cache
def pf(n):
    p=2;f={}
    while p*p<=n:
        if n%p==0:
            v=0
            while n%p==0:n//=p;v+=1
            f[p]=v
        p=3 if p==2 else p+2
    if n>1:f[n]=1
    return f
def main(y):
    ts=[list(map(int,l.split()))for l in(d/f'tetra-{y}.tsv').read_text().splitlines()]
    bests={};counts=0
    for line in(d/f'neighbors-{y}.tsv').read_text().splitlines():
        idx,*X=map(int,line.split());B=ts[idx][-4:]
        counts+=1<<len(X)
        for x in X:
            assert x>0 and x not in B and all(max(pf(b+x),default=1)<=y for b in B)
        lookup={}
        for i,x in enumerate(X):
            for j,z in enumerate(X[:i]):
                lookup[i,j]=frozenset(p for p in pf(x+z)if p>y)
        used=[frozenset()]
        for mask in range(1,1<<len(X)):
            b=mask&-mask;i=b.bit_length()-1;prev=mask^b
            ns=used[prev];v=prev
            while v:
                e=v&-v;j=e.bit_length()-1;ns=ns.union(lookup[max(i,j),min(i,j)]);v^=e
            used.append(ns);k=len(ns)
            if k>4:continue
            size=4+mask.bit_count()
            if k in bests and bests[k]['size']>=size:continue
            A=sorted(B+[x for j,x in enumerate(X)if mask>>j&1])
            supp=set().union(*(pf(a+b)for a,b in combinations(A,2)));assert supp-{p for p in supp if p<=y}==ns
            bests[k]=dict(size=size,seed_index=idx,positive_vertices=A,extra_primes=sorted(ns),all_support=sorted(supp))
    return dict(y=y,subsets=counts,by_exact_extra_prime_count=bests)
if __name__=='__main__':
    out=[main(y)for y in[19,29,37]]
    (d/'palette-check.json').write_text(json.dumps(out,indent=2)+'\n')
    for r in out:print(r['y'],r['subsets'],[(k,x['size'],x['extra_primes'])for k,x in r['by_exact_extra_prime_count'].items()])
