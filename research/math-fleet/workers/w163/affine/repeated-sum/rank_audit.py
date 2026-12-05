"""Exact binary rank audit for the arbitrary repeated-sum lift theorem."""
from itertools import combinations
from math import comb
import random

def plane(a,b,c):
    return tuple(sorted((a^b,a^c,b^c)))

def rank(rows):
    piv={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in piv: x^=piv[i]
            else: piv[i]=x; break
    return len(piv)

def edge_groups(A,B):
    pos={(a,b):i for i,(a,b) in enumerate((a,b) for a in A for b in B)}
    groups={}
    def add(a,b,c,d,primitive):
        x,y=sorted((a^b,c^d))
        assert x!=y
        groups.setdefault((x,y),[]).append(((1<<pos[a,b])^(1<<pos[c,d]),primitive))
    for b in B:
        for a,c in combinations(A,2): add(a,b,c,b,(A[0],a,c))
    for a in A:
        for b,d in combinations(B,2): add(a,b,a,d,(B[0],b,d))
    return groups

def audit(m, pairs):
    n=1<<m
    planes=sorted({plane(0,a,b) for a,b in combinations(range(1,n),2)})
    ids={p:i for i,p in enumerate(planes)}
    def bit(t): return (1<<ids[plane(*t)]) if len(set(t))==3 else 0
    def internal(S):
        return [bit(t[:3])^bit((t[0],t[1],t[3]))^bit((t[0],t[2],t[3]))^bit(t[1:])
                for t in combinations(S,4)]
    count=0
    for A,B in pairs:
        groups=edge_groups(A,B)
        base=internal(A)+internal(B)
        rows=[]; aug=[]; p=len(planes)
        for edges in groups.values():
            u,x=edges[0]
            for v,y in edges[1:]:
                rows.append(u^v)
                aug.append(((u^v)<<p)^bit(x)^bit(y))
        s=len({a^b for a in A for b in B})
        assert rank(rows)==len(A)*len(B)-s
        assert rank(aug+base)==rank(rows)+rank(base)
        E=len(B)*comb(len(A),2)+len(A)*comb(len(B),2)
        assert len(groups)-s+1<=E-len(A)*len(B)+1
        count+=1
    print("dimension",m,"checked",count,"no inconsistent rhs or rank mismatch")

def sidon_audit():
    checks=0
    for n in range(1,9):
        U=[1<<i for i in range(n)]
        for a in range(1,n+1):
            for b in range(1,n+1):
                t=a+b-n
                if t<0 or t>min(a,b): continue
                A=U[:a]; B=U[:t]+U[a:]
                assert len(B)==b
                groups=edge_groups(A,B)
                s=len({x^y for x in A for y in B})
                E=b*comb(a,2)+a*comb(b,2)
                loss=3*comb(t,3)+3*comb(t,2)
                r=comb(t,2)+t-1 if t else 0
                assert len(groups)==E-loss and a*b-s==r
                assert len(groups)-s+1==E-a*b+1-loss+r
                checks+=1
    print("Sidon incidence types checked",checks)

if __name__=="__main__":
    sidon_audit()
    sets=[s for i in range(1,9) for s in combinations(range(8),i) if 0 in s]
    audit(3, ((a,b) for a in sets for b in sets))
    rng=random.Random(163)
    for m in (4,5,6):
        n=1<<m
        def pairs():
            for _ in range(4000):
                a,b=(rng.randrange(3,min(12,n)+1) for _ in range(2))
                yield tuple(sorted(rng.sample(range(n),a))),tuple(sorted(rng.sample(range(n),b)))
        audit(m,pairs())
