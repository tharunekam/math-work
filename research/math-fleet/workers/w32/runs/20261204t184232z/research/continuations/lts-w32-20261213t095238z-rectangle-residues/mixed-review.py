from itertools import product, combinations
from collections import defaultdict
from math import prod, gcd
from functools import reduce
import json
from replay import POOLS, norm, sub, dist, tag

def make(pairs,types):
    ps=[a*a+b*b for a,b in pairs];P=prod(ps);U=[];V=[]
    for j,((a,b),p,t) in enumerate(zip(pairs,ps,types)):
        gamma=[(a,b),(-a,-b)];cross=gamma+[(a,-b),(-a,b)];zero=[(0,0)]
        aopts,bopts={'L':(gamma,gamma),'A':(zero,cross),'B':(cross,zero),'R':([(a,0),(-a,0)],[(0,b),(0,-b)])}[t]
        def lift(W):return [((-y if j%2 else x)*(P//p),(x if j%2 else y)*(P//p)) for x,y in W]
        U.append(lift(aopts));V.append(lift(bopts))
    def mask(W):return [(sum(x for x,y in v),sum(y for x,y in v)) for v in product(*W)]
    return ps,mask(U),mask(V)

def check(ps,A,B,types,pairs,full):
    P=prod(ps);assert len(A)==len(B) and len(set(A+B))==2*len(A)
    for p,t in zip(ps,types):
        a,b={tag(z,p) for z in A},{tag(z,p) for z in B}
        assert all(dist(x,y)%p==0 for x,y in product(a,b))
        if t=='A':assert a=={(0,0)} and (0,0) not in b
        if t=='B':assert b=={(0,0)} and (0,0) not in a
        if t=='L':assert all(dist(x,y)%p==0 for x,y in product(a|b,a|b))
        if t=='R':assert all(x!=y for x,y in product(a,b)) and all(dist(x,y)%p for S in (a,b) for x,y in combinations(S,2))
    V={sub(a,b) for a,b in product(A,B)};L={norm(v) for v in V};assert all(d>0 and d%P==0 for d in L)
    if full:assert len(V)==3**types.count('L')*4**(len(types)-types.count('L'))
    stats=[];checks=sharp=0
    for side,(S,T) in enumerate(((A,B),(B,A))):
        maximum=coll=active=0
        for a in S:
            F=defaultdict(list)
            for b in T:F[dist(a,b)].append(b)
            m=max(map(len,F.values()));maximum=max(maximum,m);active+=m>1
            for C in F.values():
                for b,c in combinations(C,2):
                    coll+=1;d=dist(b,c)
                    for p,t,(x,y) in zip(ps,types,pairs):
                        u,v=tag(b,p),tag(c,p)
                        if t=='L':e=1
                        elif t=='R':e=3 if u==v else 0
                        elif (side==0 and t=='B') or (side==1 and t=='A'):e=3
                        else:
                            # Classify the two isotropic arms by x + i*y mod p.
                            i=(-x*pow(y,-1,p))%p
                            e=int(((u[0]+i*u[1])%p==0)==((v[0]+i*v[1])%p==0))
                        if e:
                            assert d%p**e==0
                            sharp+=d%p**(e+1)!=0
                        checks+=1
        stats.append(dict(max=maximum,coll=coll,active=active))
    return dict(n=len(A),K=len(L),differences=len(V),gcd=str(reduce(gcd,L)),P=str(P),R2=str(max(map(norm,A+B))),stats=stats,checks=checks,sharp=sharp)

def main():
    out=[]
    for pairs in POOLS[1:]:
        k=len(pairs)
        for mode in ('mixed','heavy-stars','line-rect'):
            types=['L']*k
            if mode=='mixed':types[0],types[-1],types[k//2]='A','B','R'
            elif mode=='heavy-stars':types[0],types[1],types[-2],types[-1]='A','B','A','B'
            else:types[k//2]='R'
            ps,A,B=make(pairs,types)
            out.append(check(ps,A,B,types,pairs,True))
            out.append(check(ps,sorted(A,key=norm)[:len(A)//2],sorted(B,key=norm)[:len(B)//2],types,pairs,False))
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
