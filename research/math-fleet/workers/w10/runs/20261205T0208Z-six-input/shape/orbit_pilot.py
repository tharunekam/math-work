"""Prove affine-square obstruction via every reduced generalized Pell seed."""
import json,sys
from math import gcd,isqrt
from pathlib import Path
from itertools import product
from functools import lru_cache
from sympy import primerange
from sympy.solvers.diophantine.diophantine import diop_DN
older=Path(__file__).resolve().parents[2]/'mo511399'/'three-pair-sums'
sys.path.insert(0,str(older))
from shape_pell import options
@lru_cache(None)
def squaremap(m):
    r={}
    for y in range(m):
        r.setdefault(y*y%m,[]).append(y)
    return r

def allowed(row,i,j,u,v,m):
    roots=squaremap(m)
    result=set()
    for n in range(m):
        targets=[(a*n+b)%m for a,b in zip(row['slopes'],row['offset'])]
        if all(t in roots for t in targets):
            for s,t in product(roots[targets[i]],roots[targets[j]]):
                result.add((u*s%m,v*t%m))
    return result

def cycles(D,N,A,B,m,seed,ok):
    U,V=seed[0]%m,seed[1]%m
    seen=set()
    indexes=[]
    while (U,V) not in seen:
        if (U,V) in ok:
            indexes.append(len(seen))
        seen.add((U,V))
        U,V=(A*U+B*D*V)%m,(B*U+A*V)%m
    assert (U,V)==(seed[0]%m,seed[1]%m)
    return len(seen),indexes

def solve(row,limit=1000):
    mods=[2,4,8,16,3,9,27,5,25,7,49]+list(primerange(11,500))+[32,64,81,121,169,289,361,529,625]
    def attempt(plan):
        _,i,j,D,N,u,v,_=plan
        cases=diop_DN(D,1)
        if not cases or D==1:return
        A,B=map(int,cases[0]);assert A*A-D*B*B==1
        Ymax=isqrt(N*(A-1)//(2*D))
        if Ymax>limit:return
        seeds=[]
        for V in range(-Ymax,Ymax+1):
            U=isqrt(D*V*V+N)
            if U*U-D*V*V==N:
                seeds.append((U,V))
        tests=[{} for _ in seeds]
        for m in mods:
            if all(z.get('proof') for z in tests):break
            ok=allowed(row,i,j,u,v,m)
            for seed,z in zip(seeds,tests):
                if z.get('proof'):continue
                length,inds=cycles(D,N,A,B,m,seed,ok)
                if not inds:
                    z['proof']=[m,length]
        return dict(pair=[i,j],multipliers=[u,v],D=D,N=N,unit=[A,B],maxV=Ymax,seeds=seeds,tests=tests,done=all(z.get('proof') for z in tests))
    out=[]
    for plan in options(row['slopes'],row['offset']):
        res=attempt(plan)
        if res is not None:
            out.append(res)
            if res['done']:break
    return out
if __name__=='__main__':
    allcases=json.loads((older/'shape-summary.json').read_text())['completed']
    print(json.dumps([dict(M=row['M'],k=row['k'],proofs=solve(row)) for row in allcases],indent=2))
