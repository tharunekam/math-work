"""Exhaust the primitive signed shape range, using only the Python standard library."""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from math import gcd,isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
MODS=(16,9,25,49,11,13,17,19,23,29,31,37,41,43,64,81,121,169)
def join(a,m,b,n):
    g=gcd(m,n)
    if (b-a)%g: return None
    p=n//g
    t=0 if p==1 else ((b-a)//g)*pow(m//g,-1,p)%p
    return ((a+m*t)%(m*p),m*p)

@lru_cache(None)
def roots(m):
    table=[[] for _ in range(m)]
    for x in range(m): table[x*x%m].append(x)
    return table

def test_orbits(A,B,cert):
    i,j=cert['pair']
    u,v=cert['multipliers']
    D,N=cert['D'],cert['N']
    e,f=cert['unit']
    assert u > 0 and v > 0
    assert u*u*A[i]-D*v*v*A[j]==0 and u*u*B[i]-D*v*v*B[j]==N
    assert e>1 and f>0 and N>0 and e*e-D*f*f==1
    limit=isqrt((N*(e-1))//(2*D))
    assert cert['maxV']==limit
    seeds={}
    for y in range(-limit,limit+1):
        x=isqrt(D*y*y+N)
        if x*x==D*y*y+N: seeds[x,y]=True
    signed_tests=cert['seedTests']
    assert set(seeds)=={(x,y) for x,y,m,t in signed_tests} and len(seeds)==len(signed_tests)
    for x,y,m,t in signed_tests:
        possible=set()
        for n in range(m):
            rs=[roots(m)[(a*n+b)%m] for a,b in zip(A,B)]
            if all(rs):
                possible.update((u*p%m,v*q%m) for p,q in product(rs[i],rs[j]))
        c=(x%m,y%m); orbit=set()
        while c not in orbit:
            orbit.add(c)
            X,Y=c; c=( (e*X+D*f*Y)%m, (f*X+e*Y)%m )
        assert c==(x%m,y%m) and len(orbit)==t and orbit.isdisjoint(possible)
    return len(seeds)

def main():
    certificates={(z['M'],tuple(z['shape'])):z for z in json.loads((HERE/'shape28-orbits.json').read_text())}
    used=set(); counts=Counter(); total=0; seeds=0
    for M in (1,2):
        labels=[k for k in range(-28,29) if k and (M==1 or k%2)]
        for K in combinations(labels,3):
            marks=[(sum(K)-k)//M for k in K]
            if min(marks)<1 or gcd(*K)!=1: continue
            res=(0,1)
            for k in K:
                res=join(*res,M*k,k*k)
                if res is None:break
            if res is None:continue
            total+=1
            d,L=res
            d+=max(0,(max(M*k+k*k for k in K)-d+L-1)//L)*L
            A=[x*(L//(k*k)) for x,k in zip(marks,K)]
            B=[1+x*((d-M*k)//(k*k)) for x,k in zip(marks,K)]
            assert all((d-M*k)%(k*k)==0 and (d-M*k)//(k*k)>=1 for k in K)
            for m in MODS:
                if not any(all(roots(m)[(a*n+b)%m] for a,b in zip(A,B)) for n in range(m)):
                    counts[m]+=1;break
            else:
                key=(M,K); used.add(key)
                seeds+=test_orbits(A,B,certificates[key])
    assert used==set(certificates)
    assert total==sum(counts.values())+len(used)==3080
    print(json.dumps(dict(shape_bound=28,all_heights=True,shapes=total,
        directly_obstructed=sum(counts.values()),modulus_counts=counts,
        orbit_certificates=len(used),total_reduced_seeds=seeds,compatible_shapes=0),indent=2))
if __name__=='__main__':main()
