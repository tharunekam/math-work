"""Search for integer weights by convex optimization. The separate verifier uses no LP."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import json, os, sys
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

DIR=Path(__file__).resolve().parent
LIMIT=2**20

def powers(base):
    v=1
    while v<=LIMIT:
        yield v
        v*=base

def family(residue):
    scales=(1,4,16,64)
    return sorted({a*x+b*y for x in powers(9) for y in powers(25)
                   for a,b in product(scales,repeat=2)
                   if a*x+b*y<=LIMIT and (residue-a*x-b*y)%8 in (1,2,5)})


@lru_cache(None)
def inert_divisors(d):
    factors=[]
    p=2
    while p*p<=d:
        if d%p==0:
            if p%4==3: factors.append(p)
            while d%p==0:d//=p
        p=3 if p==2 else p+2
    if d%4==3:factors.append(d)
    return factors


def masks(vals,p):
    def tree(group,place,depth):
        if len(group)==1:
            yield frozenset(group)
            return
        child=defaultdict(list)
        for i in group: child[(vals[i]//place)%p].append(i)
        if depth%2 and len(child)<p:
            yield frozenset(group)
            return
        members=set(group)
        for g in child.values():
            fixed=(members-set(g)) if depth%2 else set()
            for below in tree(g,place*p,depth+1):
                yield fixed|below
    return sorted({tuple(sorted(s)) for s in tree(list(range(len(vals))),1,0) if len(s)>=2})


def main():
    residue=3 if "--r3" in sys.argv[1:] else 7
    vals=family(residue)
    m=len(vals)
    assert m=={3:140,7:92}[residue]
    ps=sorted({p for a,b in combinations(vals,2) for p in inert_divisors(b-a)})
    blocks=[masks(vals,p) for p in ps]
    row=[];col=[];v=[];rhs=[]
    def constraint(w):
        i=len(rhs)
        for j,x in w:
            row.append(i);col.append(j);v.append(x)
        rhs.append(0)
    for j in range(m):constraint([(j,1),(m,-1)])
    for t,groups in enumerate(blocks):
        for mask in groups:constraint([(j,1) for j in mask]+[(m,-1),(m+1+t,-1)])
    mat=coo_matrix((v,(row,col)),shape=(len(rhs),m+1+len(ps))).tocsr()
    eq=np.zeros((1,mat.shape[1]));eq[0,:m]=1
    for k in ([26] if residue==3 else range(20,28)):
        obj=np.zeros(mat.shape[1]);obj[m]=k;obj[m+1:]=1
        sol=linprog(obj,A_ub=mat,b_ub=rhs,A_eq=eq,b_eq=[m],
                    bounds=(0,None),method='highs')
        assert sol.success,sol.message
        print(k,sol.fun,flush=True)
        if sol.fun>=2*m-1e-7: break
        # Prefer small integer weights whenever rounding retains the bound.
        best=None
        for den in (1,2,3,4,5,8,10,20,50,100,1000,10000,100000,1000000):
            w=[int(round(den*max(x,0))) for x in sol.x[:m]]
            if not max(w):continue
            cap=[max([max(w)]+[sum(w[i] for i in g) for g in groups]) for groups in blocks]
            maxsum=sum(sorted(cap+[max(w)]*k,reverse=True)[:k])
            if maxsum<2*sum(w):
                best=dict(limit=LIMIT,r=residue,offsets=vals,weights=w,excluded_prime_count=k,
                          total_weight=sum(w),largest_k_capacity_sum=maxsum)
                break
        if best:
            (DIR/('weights3.json' if residue==3 else 'weights.json')).write_text(json.dumps(best,indent=2)+'\n')
            print('certified',best['excluded_prime_count'],best['total_weight'],maxsum,flush=True)
    print('collision primes',len(ps),'rows',len(rhs),flush=True)

if __name__=='__main__': main()
