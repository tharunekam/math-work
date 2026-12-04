"""One genuine end-deletion counterexample and one disjoint marked-prime construction."""
from itertools import combinations
from math import gcd,isqrt,lcm
import json

def block(n,k):return list(range(n+1,n+k+1))
def prime(n):return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def extend(x,M,r,q):
    assert gcd(M,q)==1
    return x+M*((r-x)*pow(M,-1,q)%q)

def example():
    k,n,m=10,9,12
    L,R=block(n,k),block(m,k)
    lc=lcm(*L);assert lc==lcm(*R)
    trim=[[lcm(*v[:-1]),lcm(*v[1:])] for v in (L,R)]
    assert not set(trim[0]).intersection(trim[1])
    return {"block_starts":[n,m],"length":k,"lcms":[lc,lc],"endpoint_trims":trim,
            "endpoint_loss_factors":[[lc//s for s in pair]for pair in trim],"disjoint":m>=n+k}

def path(k):
    edges=sorted([(i,i) for i in range(1,k+1)]+[(i+1,i) for i in range(1,k)])
    primes=[p for p in range(k+1,50*k) if prime(p)][:len(edges)]
    assert len(primes)==2*k-1
    n=m=0;M=1
    for (i,j),p in zip(edges,primes):
        n=extend(n,M,p-i,p*p);m=extend(m,M,p-j,p*p);M*=p*p
    n+=M;m+=4*M
    assert m>=n+k
    L,R=block(n,k),block(m,k)
    masksL=[0]*k;masksR=[0]*k
    for z,((i,j),p)in enumerate(zip(edges,primes)):
        assert [(v%p==0)for v in L]==[a==i for a in range(1,k+1)]
        assert [(v%p==0)for v in R]==[a==j for a in range(1,k+1)]
        assert L[i-1]%(p*p)==p and R[j-1]%(p*p)==p
        masksL[i-1]|=1<<z;masksR[j-1]|=1<<z
    def masks(own):
        out={0}
        for x in own:out|={y|x for y in out}
        return out
    match=masks(masksL)&masks(masksR)
    assert match=={0,(1<<len(edges))-1}
    assert lcm(*L)!=lcm(*R)
    return {"length":k,"positive_disjoint_starts":[n,m],"marked_primes":primes,
      "owner_pairs":edges,"matched_subset_mask_counts":len(match),"proper_nonempty_subset_lcms_all_unequal":True,
      "unrestricted_full_lcms_equal":False}
print(json.dumps({"end_deletion":example(),"disjoint_CRT_control":path(7)},indent=2))
