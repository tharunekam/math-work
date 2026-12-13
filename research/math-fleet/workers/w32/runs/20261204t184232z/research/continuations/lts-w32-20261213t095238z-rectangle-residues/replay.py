from itertools import product, combinations
from collections import Counter, defaultdict
from math import gcd, prod
from functools import reduce
import json

POOLS = [
    [(2,1),(3,2),(4,1),(5,2)],
    [(2,1),(3,2),(28,15),(23,22),(30,11),(32,3)],
    [(10,1),(10,3),(8,7),(11,4),(232,215),(291,124),(310,63),(253,190)],
    [(100,3),(89,46),(94,35),(87,50),(93,38),(2900,1261),(2579,1830),(2720,1613),(3158,165),(2785,1498)]
]
WITNESSES = [
    ([5,13],[(0,0),(-1,0),(25,0)],[(-33,4),(-33,-4),(32,9)]),
    ([5,17],[(0,0),(17,0),(-8,-20)],[(-49,8),(-44,23),(41,-28)]),
    ([5,29],[(0,0),(-29,-29),(-14,56)],[(-111,2),(-106,-33),(97,54)]),
    ([13,29],[(0,0),(91,78),(58,-116)],[(-118,5),(-110,-43),(85,-82)]),
    ([13,101],[(0,0),(-34,-633),(-606,303)],[(-657,308),(-488,-537),(623,372)]),
    ([5,13,29],[(0,0),(-389,-371),(-650,325)],[(-173,46),(-86,-157),(74,163)])
]
def norm(a): return a[0]**2+a[1]**2
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def dist(a,b): return norm(sub(a,b))
def tag(a,p): return a[0]%p,a[1]%p

def make(pairs,rot):
    ps=[a*a+b*b for a,b in pairs]; P=prod(ps)
    U=[]; V=[]
    for i,((a,b),p) in enumerate(zip(pairs,ps)):
        c=P//p
        U.append((0,a*c) if rot and i%2 else (a*c,0))
        V.append((-b*c,0) if rot and i%2 else (0,b*c))
    def mask(W):
        return [(sum((1-2*((t>>j)&1))*w[0] for j,w in enumerate(W)),sum((1-2*((t>>j)&1))*w[1] for j,w in enumerate(W))) for t in range(2**len(W))]
    return ps,mask(U),mask(V)

def verify(ps,A,B):
    P=prod(ps)
    assert len(A)==len(B) and len(set(A+B))==2*len(A)
    for p in ps:
        a,b=set(map(lambda x:tag(x,p),A)),set(map(lambda x:tag(x,p),B))
        assert 1<=len(a)<=2 and 1<=len(b)<=2
        assert all(dist(x,y)%p==0 and x!=y for x,y in product(a,b))
        assert all(dist(x,y)%p!=0 for C in (a,b) for x,y in combinations(C,2))
    L=Counter(dist(a,b) for a,b in product(A,B))
    assert all(d>0 and d%P==0 for d in L)
    maxima=[]; colls=[]; checks=0; sharp=0; triples=0; det_bonus=0
    for S,T in ((A,B),(B,A)):
        max_f=0; count=0
        for a in S:
            F=defaultdict(list)
            for b in T: F[dist(a,b)].append(b)
            max_f=max(max_f,max(map(len,F.values())))
            for C in F.values():
                for b,c in combinations(C,2):
                    count+=1; d=dist(b,c)
                    for p in ps:
                        if tag(b,p)==tag(c,p):
                            assert d%p**3==0
                            sharp+=d%p**4!=0
                        else: assert d%p!=0
                        checks+=1
                for b,c,d in combinations(C,3):
                    u,v=sub(c,b),sub(d,b); det=u[0]*v[1]-u[1]*v[0]
                    D=prod(p**3 if tag(b,p)==tag(c,p)==tag(d,p) else p for p in ps)
                    assert det and det%(2*D)==0
                    det_bonus+=D>P
                    triples+=1
        maxima.append(max_f); colls.append(count)
    return dict(n=len(A),K=len(L),P=str(P),gcd=str(reduce(gcd,L)),R2=str(max(map(norm,A+B))),maxima=maxima,collisions=colls,checks=checks,sharp=sharp,triples=triples,det_bonus=det_bonus,edges=sum(L.values()))

def main():
    cases=[]
    for pairs in POOLS:
        for rot in (False,True):
            ps,A,B=make(pairs,rot)
            cases.append(verify(ps,A,B))
            def shortest(S): return sorted(S,key=norm)[:len(S)//2]
            cases.append(verify(ps,shortest(A),shortest(B)))
    witnesses=[verify(ps,A,B) for ps,A,B in WITNESSES]
    print(json.dumps(dict(cases=cases,witnesses=witnesses),indent=2))
if __name__=='__main__': main()
