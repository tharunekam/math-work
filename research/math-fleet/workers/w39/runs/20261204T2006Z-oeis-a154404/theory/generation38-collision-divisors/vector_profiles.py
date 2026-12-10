"""Weight-independent exact collision profiles for all prime factors of a primitive cofactor."""
from collections import defaultdict
from math import gcd,prod
from functools import lru_cache
from fractions import Fraction as Q
from collision_profile import fib

@lru_cache(None)
def totient(n):
    from sympy import totient as f
    return int(f(n))

def bucket_vectors(P,ms):
    den=totient(P); groups={}; gs=[gcd(P,m) for m in ms]
    for s in range(P):
        if s==0 or P%4==0 and s==P//2 or P%8==4 and s in (P//4,3*P//4):continue
        g=gcd(s,P);v=tuple(den//totient(P//g) if g==gm else 0 for gm in gs)
        if not any(v):continue
        t=(-s)%P if s%2 else (P//2-s)%P if P%4==0 else s
        k=min(s,t);groups[k]=tuple(a+b for a,b in zip(groups.get(k,(0,)*len(ms)),v))
    return den,groups

def pareto(vectors):
    vs=set(vectors)
    return tuple(sorted(v for v in vs if not any(v!=w and all(a<=b for a,b in zip(v,w)) for w in vs)))

def strip(r,d):
    original=r
    while (g:=gcd(r,d))>1:r//=g
    return original//r,r

def conditional_buckets(P,coords,d):
    """For each coordinate (m,a), condition a uniform unit u on u=a mod d."""
    assert all(gcd(a,d)==1 for m,a in coords)
    den=totient(P);groups={};rules=[]
    for m,a in coords:
        g=gcd(P,m);q=P//g;h=gcd(q,d)
        rules.append((g,q,h,pow(m//g,-1,q),a,den//totient(q)*totient(h)))
    for s in range(P):
        if s==0 or P%4==0 and s==P//2 or P%8==4 and s in (P//4,3*P//4):continue
        v=tuple(w if s%g==0 and gcd(s//g,q)==1 and ((s//g)*inv-a)%h==0 else 0 for g,q,h,inv,a,w in rules)
        if not any(v):continue
        t=(-s)%P if s%2 else (P//2-s)%P if P%4==0 else s;k=min(s,t)
        groups[k]=tuple(a+b for a,b in zip(groups.get(k,(0,)*len(coords)),v))
    return den,groups

def profiles_from_groups(den,g,R,ncoords):
    base=pareto(g.values())
    if not base:base=((0,)*ncoords,)
    # Group cross-pairs by their weight-independent coefficient vectors.
    odd=defaultdict(list);even=defaultdict(list)
    for s,v in g.items():(odd if s%2 else even)[v].append(fib(s)[0]%R)
    supports=defaultdict(lambda:1)
    for v,aa in odd.items():
        for w,bb in even.items():
            c=tuple(x+y for x,y in zip(v,w))
            if any(all(x<=y for x,y in zip(c,b)) for b in base):continue
            d=supports[c]
            if d%R:
                for x in aa:
                    for y in bb:
                        d=d*(x-y)%R
                        if d==0:break
                    if d==0:break
            supports[c]=d
    parts=[(R,base)]
    for v,d in sorted(supports.items()):
        if gcd(d,R)==1:continue
        nxt=[]
        for r,vs in parts:
            yes,no=strip(r,d)
            if yes>1:nxt.append((yes,pareto(vs+(v,))))
            if no>1:nxt.append((no,vs))
        parts=nxt
    # Different prime powers can have the same final Pareto set.
    merged=defaultdict(lambda:1)
    for r,vs in parts:merged[vs]*=r
    out=sorted((r,vs) for vs,r in merged.items())
    assert prod(r for r,vs in out)==R
    assert all(gcd(r,t)==1 for i,(r,vs) in enumerate(out) for t,_ in out[i+1:])
    return den,out

def profiles(P,ms,R):
    """Return (common denominator, disjoint (cofactor, coefficient-vectors) records)."""
    den,g=bucket_vectors(P,tuple(ms))
    return profiles_from_groups(den,g,R,len(ms))

def conditional_profiles(P,coords,d,R):
    den,g=conditional_buckets(P,coords,d)
    return profiles_from_groups(den,g,R,len(coords))

def evaluate(P,ms,ws,R):
    den,ps=profiles(P,ms,R);result=defaultdict(lambda:1)
    for r,vs in ps:
        mass=max(sum(a*b for a,b in zip(v,ws)) for v in vs)
        result[Q(mass,den*sum(ws))]*=r
    return sorted(result.items(),reverse=True)

if __name__=='__main__':
    from collision_profile import H,partition
    import random
    rng=random.Random(20261210);num=0
    for P in range(182,601,2):
        R=H(P)
        if R<=1:continue
        for ms in [(3,6,9,12,15,18),(1,2,4,5,7,8)]:
            den,ps=profiles(P,ms,R)
            for _ in range(3):
                weights=tuple(rng.randint(0,12) for m in ms)
                if not any(weights):continue
                r=defaultdict(lambda:1)
                for v,vs in ps:r[Q(max(sum(a*b for a,b in zip(w,weights)) for w in vs),den*sum(weights))]*=v
                expected,_=partition(P,list(zip(ms,weights)),R)
                # Zero-weight entries in original partition can leave artificial zero-mass groups;
                # they do not change the actual max, so merging by weight suffices.
                assert sorted(r.items(),reverse=True)==expected,(P,ms,weights,r,expected)
                num+=1
    print('All weight-independent evaluations agree:',num)
