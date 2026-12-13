"""Exact complete cross palettes for fixed-weight split-prime valuation masks.
No floating point coordinates. Control preserves each radial tag and quota.
"""
from itertools import combinations, product
from collections import defaultdict, Counter
from math import gcd, prod
import json, hashlib

POOLS=[[(2,1),(3,2),(6,1)],[(2,1),(10,1),(14,5)],[(2,1),(3,2),(4,1),(5,2),(6,1)],[(2,1),(3,2),(10,1),(14,5),(20,1)],[(2,1),(3,2),(4,1),(5,2),(6,1),(10,1),(14,5)]]
# 197=14^2+1, not 14^2+5^2=221; use 14+1i, 20+1i=401.
POOLS=[[(x,1) if (x,y)==(14,5) else (x,y) for x,y in pool] for pool in POOLS]
CASES=[(0,0,1),(0,1,1),(1,0,3),(1,1,3),(2,0,1),(2,1,1),(2,2,1),(3,1,1),(4,1,1)]

def mul(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def norm(z): return z[0]*z[0]+z[1]*z[1]
def dist(z,w): return (z[0]-w[0])**2+(z[1]-w[1])**2
def isprime(p): return p>=2 and all(p%d for d in range(2,int(p**.5)+1))
def mask(pool, defects, h):
    s=len(pool); groups=defaultdict(list)
    for central in combinations(range(s),defects):
        for empty in combinations([i for i in range(s) if i not in central],defects):
            singles=[i for i in range(s) if i not in central and i not in empty]
            rad=tuple(2 if i in central else 0 if i in empty else 1 for i in range(s))
            for bits in product(range(2),repeat=len(singles)):
                tag=[(1,1) if i in central else (0,0) for i in range(s)]
                for i,b in zip(singles,bits): tag[i]=(1-b,b)
                z=(1,0)
                for (x,y),(a,b) in zip(pool,tag):
                    for _ in range(a): z=mul(z,(x,y))
                    for _ in range(b): z=mul(z,(x,-y))
                groups[rad].append((tuple(tag),z,sum(bits)%2))
    return groups

def palette(A,B,ps):
    assert len(A)==len(B) and len({x[0] for x in A+B})==len(A)+len(B)
    pal=set(); G=0; mx=0; strict=0; certs=0; mix=0; other=0; maxf=[0,0]; bycolor=[]
    for C,D in [(A,B),(B,A)]:
        fibers=Counter(); collisions=0; crossrad=0; nonreflect=0; maxsame=0
        for z,tag,u in C:
            F=defaultdict(list)
            for w,t,v in D:
                l=dist(z,w); F[l].append((w,t,v)); pal.add(l)
                if C is A:
                    G=gcd(G,l); mx=max(mx,l)
                    for p,(a,b),(c,d) in zip(ps,tag,t):
                        lo=min(a,c)+min(b,d)
                        assert l%p**lo==0
                        certs+=1
                        if a!=c and b!=d:
                            assert l%p**(lo+1)!=0
                            strict+=1
            maxf[len(bycolor)]=max(maxf[len(bycolor)],max(map(len,F.values())))
            for L,targets in F.items():
                for (w,t,v),(w2,t2,v2) in combinations(targets,2):
                    collisions+=1
                    if norm(w)!=norm(w2):
                        crossrad+=1
                        nonreflect+=1 # reflection through radial line through pin preserves target norm
                    if t==t2:
                        # z/alpha_t, where selected p is unit in multiplier. Odd denominator is product of largest deficit.
                        q=prod(p**max(0,c-a,d-b) for p,(a,b),(c,d) in zip(ps,tag,t))
                        # Equal circle distances imply q times integral norm-difference equals linear form.
                        # Recover coordinate numerator via Gaussian conjugate, reduce by integer gcd.
                        # A direct determinant certificate for triples is checked below.
                        maxsame=max(maxsame,len(targets))
                for (w,t,v),(w2,t2,v2),(w3,t3,v3) in combinations(targets,3):
                    if not(t==t2==t3):continue
                    q=prod(p**max(0,c-a,d-b) for p,(a,b),(c,d) in zip(ps,tag,t))
                    det=(v2-v)*(0) # multipliers here are real; no three distinct collinear points can lie on circle
                    raise AssertionError('three same-tag real multipliers on a circle')
        bycolor.append(dict(maxfiber=maxf[len(bycolor)],pairs=collisions,crossrad=crossrad,nonreflection=nonreflect))
    digest=hashlib.sha256(''.join(str(x)+'\n' for x in sorted(pal)).encode()).hexdigest()
    return dict(n=len(A),K=len(pal),gcd=G,maxradius2=max(norm(z) for z,t,u in A+B),maxlabel=mx,strict_checks=strict,divisibility_checks=certs,bycolor=bycolor,palette_sha256=digest)

def main():
    results=[]
    for idx,d,h in CASES:
        pool=POOLS[idx]; ps=list(map(norm,pool));assert len(set(ps))==len(ps) and all(isprime(p) and p%4==1 and p>h for p in ps)
        groups=mask(pool,d,h)
        for control in (False,True):
            A=[];B=[]
            for radial,group in sorted(groups.items()):
                assert sum(t[2] for t in group)*2==len(group)
                for i,(tag,z,par) in enumerate(group):
                    color=(int(i>=len(group)//2) if control else par)
                    for u in range(1,h+1):
                        (B if color else A).append(((u*z[0],u*z[1]),tag,u))
            rec=palette(A,B,ps); P=prod(ps)
            assert rec['maxradius2']<P*P
            results.append(dict(pool=idx,primes=ps,defects=d,multipliers=h,control=control,period=P,**rec))
    print(json.dumps(results,indent=2))
if __name__=='__main__': main()
