from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
from math import prod, gcd, isqrt
import json

CASES = [
 ('pair',['R2','T3'],[[17,1009],[29,10037]],1),
 ('mixed3',['R2','R3','T4'],[[17],[1009],[10037]],1),
 ('mixed4',['R2','R3','T3','T4'],[[17],[29],[1009],[10037]],1),
 ('mixed4-separated',['R2','R3','T3','T4'],[[17,1013],[29,10009],[1009,10037],[37,10061]],1),
 ('strip4',['T3']*4,[[17],[29],[1009],[10037]],1),
 ('square3',['R3','R3','T3'],[[17],[1009],[10037]],1),
 ('square4',['R4','R4','T3'],[[37],[1009],[10037]],1),
 ('square5',['R5','R5','T3'],[[73],[1009],[10037]],1),
 ('five',['R2']*4+['T3'],[[17],[29],[37],[1009],[10037]],1),
 ('variable-strip',['T3','T8','T4'],[[17],[53],[10037]],1),
 ('mixed4-half',['R2','R3','T3','T4'],[[17],[29],[1009],[10037]],2),
 ('mixed4-quarter',['R2','R3','T3','T4'],[[17],[29],[1009],[10037]],4),
 ('square4-half',['R4','R4','T3'],[[37],[1009],[10037]],2),
 ('square5-quarter',['R5','R5','T3'],[[73],[1009],[10037]],4)]

def local(spec):
    q=int(spec[1:]); rotated=spec[0]=='R'
    pts=[(x-y,x+y,(x+y)%2) if rotated else (x,y,(x+y)%2)
         for x in range(q if rotated else 2) for y in range(q)]
    r=Counter((a-c,b-d) for a,b,_ in pts for c,d,_ in pts)
    t=Counter(); s=Counter()
    for (x,y),m in r.items():
        t[x*x+y*y]+=m; s[x*x+y*y,x]+=m
    histogram=Counter()
    for (x,y),m in r.items():
        f=Fraction(len(pts)*s[x*x+y*y,x],m*t[x*x+y*y])
        histogram[f'{f.numerator}/{f.denominator}']+=m
    return pts,r,t,s,histogram

def grid(n):
    q=isqrt(2*n)
    while q*q//2<n: q+=1
    a=[(x,y) for x in range(q) for y in range(q) if (x+y)%2==0][:n]
    b=[(x,y) for x in range(q) for y in range(q) if (x+y)%2==1][:n]
    return len({(x-u)**2+(y-v)**2 for x,y in a for u,v in b})

def replay(case):
    name,specs,blocks,div=case
    Q=list(map(prod,blocks)); P=prod(Q); w=[P//q for q in Q]
    ls=list(map(local,specs)); b=len(ls)
    words=list(product(*(s[0] for s in ls)))
    coords=[(sum(wj*p[0] for wj,p in zip(w,word)),sum(wj*p[1] for wj,p in zip(w,word))) for word in words]
    M=len(coords); assert len(set(coords))==M
    colors=[sum(d[2] for d in word)%2 for word in words]
    A=[i for i,c in enumerate(colors) if c==0]; B=[i for i,c in enumerate(colors) if c==1]
    assert len(A)==len(B)
    n=len(A)//div
    if div!=1:
        def choose(L,salt):
            return [i for j,i in sorted(enumerate(L),key=lambda e: ((e[0]+1)*2654435761+salt)%2**32)[:n]]
        A=choose(A,10007);B=choose(B,101)
    # Independently enumerate all actual edges; do not decode via CRT.
    # Difference-word enumeration uses the original words for sparse masks,
    # and all odd local tuples for the full parity case.  Both yield the
    # exact oriented palette (include only A->B orientations).
    edges=Counter((coords[i][0]-coords[j][0],coords[i][1]-coords[j][1]) for i in A for j in B)
    labels={x*x+y*y for x,y in edges}; assert 0 not in labels
    maxPin=max(max(Counter((coords[i][0]-coords[j][0])**2+(coords[i][1]-coords[j][1])**2 for j in B).values()) for i in A)
    # Generate possible local difference tuples without any modular inverse.
    # Injectivity and exact overlap with directly enumerated physical vectors
    # are checked, not assumed. This is independent of the JS CRT decoder.
    groups=defaultdict(Counter); numerators=Counter(); denoms={}; siglabels=defaultdict(set); used=set()
    for ds in product(*(s[1] for s in ls)):
        X=sum(wj*d[0] for wj,d in zip(w,ds)); Y=sum(wj*d[1] for wj,d in zip(w,ds))
        if (X,Y) not in edges: continue
        assert (X,Y) not in used; used.add((X,Y)); L=X*X+Y*Y
        tt=tuple(x*x+y*y for x,y in ds); ss=tuple(x for x,y in ds)
        assert all((L-wj*wj*t)%q==0 for wj,t,q in zip(w,tt,Q))
        assert edges[X,Y]<=prod(s[1][d] for s,d in zip(ls,ds))
        num=prod(s[3][t,x] for s,t,x in zip(ls,tt,ss));den=prod(s[2][t] for s,t in zip(ls,tt))
        groups[tt][ss]+=1;numerators[tt]+=num;denoms[tt]=den;siglabels[tt].add(L)
    assert used==set(edges)
    assert sum(map(len,siglabels.values()))==len(labels)
    line=0
    for t,h in groups.items():
        c=max(h.values());assert numerators[t]<=c*denoms[t];assert 2*len(siglabels[t])>=c
        line+=(c+1)//2
    assert sum(edges.values())==n*n and line<=len(labels)
    primes=sum(blocks,[])
    return dict(name=name,specs=specs,blocks=blocks,div=div,M=M,n=n,edges=n*n,vectors=len(edges),palette=len(labels),signatures=len(groups),lineBound=line,checks=len(edges)*b,weightChecks=len(groups),gcd=str(gcd(*labels)),diameterSubperiod=4*max(x*x+y*y for i in A+B for x,y in [coords[i]])<P*P,active=sum(any(L%p==0 for L in labels) and any(L%p!=0 for L in labels) for p in primes),primeCount=len(primes),maxPin=maxPin,grid=grid(n))

if __name__=='__main__':
    out={'cases':[replay(c) for c in CASES], 'local':{s:dict(local(s)[4]) for s in ['R2','R3','R4']}, 'side3Product':3**108>2**171}
    print(json.dumps(out,indent=2))
