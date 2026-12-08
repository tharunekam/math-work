from collections import Counter
from math import gcd, isqrt
from itertools import product
import json
blocks = (((5,2,1),(13,3,2),(17,4,1)),((101,10,1),(109,10,3),(113,8,7)))
q=1
for p,_,_ in sum(blocks,()): q*=p

def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c

def norm(z): return sum(x*x for x in z)
def diff(z,w): return z[0]-w[0],z[1]-w[1]
def disk(r,par):
    return [(x,y) for x in range(-r,r+1) for y in range(-r,r+1) if x*x+y*y<=r*r and (x+y)%2==par]

def generators(mode):
    for word in product(range(3) if mode=='full-types' else (0,3,5,6),repeat=2):
        g=(1,0)
        for block,w in zip(blocks,word):
            for j,(p,x,y) in enumerate(block):
                if mode=='full-types': f=(p,0) if j==w else (x,-y if (j-w)%3==1 else y)
                else: f=(x,-y if w & (1<<j) else y)
                g=mul(g,f)
        yield g

def cloud(gs,r,par):
    return sorted({mul(g,u) for g in gs for u in disk(r,par)},key=lambda z:(norm(z),z))

def actual(mode,r):
    gs=list(generators(mode)); aa=cloud(gs,r,0);bb=cloud(gs,r,1);n=min(len(aa),len(bb));a=aa[:n];b=bb[:n]
    assert not set(a)&set(b)
    rows=[Counter(norm(diff(u,v)) for v in b) for u in a]
    cols=[Counter(norm(diff(u,v)) for u in a) for v in b]
    labels=set().union(*rows); g=0
    for k in labels:
        g=gcd(g,k);assert k>0 and k%2==1 and all(any(k%p==0 for p,_,_ in block) for block in blocks)
    es={q//gcd(q,k) for k in labels}
    def stats(rs): return min(map(len,rs)),max(max(row.values()) for row in rs),sum(c*(c-1) for row in rs for c in row.values())
    i,j,k=stats(rows);ib,jb,kb=stats(cols)
    return dict(mode=mode,R=r,types=len(gs),untrimmed=[len(aa),len(bb)],n=n,K=len(labels),gcd=g,minPin=i,maxFiber=j,ordered=k,minPinB=ib,maxFiberB=jb,orderedB=kb,eTypes=len(es),maxE=max(es),maxNorm=max(map(norm,a+b)))

def saturation(a,b,r,s):
    A=norm(a);B=norm(b);scale=10**12
    loA=isqrt(A*scale**2);loB=isqrt(B*scale**2);loAB=isqrt(A*B*scale**2)
    low=r*loA+s*loB-2*(loAB+1);high=r*(loA+1)+s*(loB+1)-2*loAB
    assert low>=0
    p=[mul(a,u) for u in disk(r,0)];q=[mul(b,v) for v in disk(s,1)]
    diffs={diff(u,v) for u in p for v in q};palette={norm(z) for z in diffs}
    tested=0;labels=set()
    for z in disk((high+scale-1)//scale,1):
        N=norm(z);k=N*scale**2
        if k<=low*low:
            assert z in diffs;tested+=1;labels.add(N)
        else: assert k>high*high,('ambiguous cutoff',N)
    return dict(alpha=a,beta=b,R=r,S=s,A=A,B=B,points=[len(p),len(q)],pairs=len(p)*len(q),actualDiffs=len(diffs),actualPalette=len(palette),tested=tested,attainedLabels=len(labels))

results=[actual(m,r) for m,r in product(('even-words','full-types'),(3,5,8))]
tests=[saturation((2,1),(2,-1),8,8),saturation((3,2),(3,-2),12,12),saturation((4,7),(4,-7),20,20),saturation((2,1),(3,2),10,11)]
print(json.dumps(dict(q=q,results=results,tests=tests,totalBalancedPairs=sum(x['n']**2 for x in results),totalSaturationPairs=sum(x['pairs'] for x in tests),totalSaturationVectors=sum(x['tested'] for x in tests)),indent=2))
