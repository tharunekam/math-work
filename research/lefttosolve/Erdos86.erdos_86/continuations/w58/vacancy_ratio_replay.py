from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from random import Random
import json

@lru_cache(None)
def layout(n):
    W=1<<(n-1)
    rows=[[x for x in range(1<<n) if not(x>>i&1)] for i in range(n)]
    idx={(i,x):i*W+k for i,row in enumerate(rows) for k,x in enumerate(row)}
    faces={}
    for i,j in combinations(range(n),2):
        faces[i,j]=[sum(1<<idx[e] for e in ((i,x),(i,x^(1<<j)),(j,x),(j,x^(1<<i))))
                    for x in range(1<<n) if not(x>>i&1 or x>>j&1)]
    parity=[sum(1<<(i*W+k) for k,x in enumerate(row) if x.bit_count()%2==0) for i,row in enumerate(rows)]
    return W, faces, parity

def flags(n,mask):
    W,faces,_=layout(n)
    if any(mask&f==f for L in faces.values() for f in L): return None
    p=[F(((mask>>(i*W))&((1<<W)-1)).bit_count(),W) for i in range(n)]
    q=[[F(0) for _ in range(n)] for _ in range(n)]
    for (i,j),L in faces.items(): q[i][j]=q[j][i]=F(sum(not(mask&f) for f in L),len(L))
    return p,q

def quad(q,b):
    n=len(b)
    return sum(q[i][j]*b[i]*b[j] for i in range(n) for j in range(n))/n**2

def run():
    rng=Random(5808); totals={}
    for n in [2,3,4,5,6]:
        W,faces,parity=layout(n); allfaces=sum(faces.values(),[]); full=(1<<W)-1
        if n<=3: candidates=range(1<<(n*W))
        else:
            candidates=[]
            for k in range(512):
                mask=rng.getrandbits(n*W)|rng.getrandbits(n*W)
                for f in allfaces:
                    if mask&f==f:
                        mask^=rng.choice([1<<j for j in range(n*W) if f>>j&1])
                candidates.append(mask)
        stats=dict(square_free=0,eligible=0,replacements=0,marks=0,expectations=0,small_gap=0)
        for mask in candidates:
            val=flags(n,mask)
            if val is None: continue
            stats['square_free']+=1
            p,q=val; d=[x-F(1,2) for x in p]; delta=sum(d)/n
            r=[sum(row)/n for row in q]; v0=sum(r)/n; beta=F(n,n-1); v=beta*v0
            if delta<=0 or v==0: continue
            stats['eligible']+=1
            R=delta*delta/(4*v); lam=delta/v; g=[d[i]-delta*r[i]/v0 for i in range(n)]
            prices={}
            for t in product([0,1],repeat=n):
                new=sum((mask&(full<<(i*W))) if t[i] else parity[i] for i in range(n))
                pp,qq=flags(n,new)  # also certifies square-freeness of each outcome
                actual=sum(pp)/n-lam*sum(map(sum,qq))/(n*(n-1))
                predicted=F(1,2)+sum(t[i]*d[i] for i in range(n))/n-lam*beta*quad(q,t)
                assert actual==predicted
                prices[t]=actual;stats['replacements']+=1
            P=max(prices.values());eps=lam*(P-F(1,2))-R
            assert eps>=0
            assert sum(prices.values())/len(prices)==F(1,2)+delta/4
            if eps<=R:
                assert (sum(map(abs,g))/n/delta)**2<=eps/R
                stats['small_gap']+=1
            marks=list(product([-1,0,1],repeat=n)) if n<=4 else [tuple(rng.choice([-1,0,1]) for _ in range(n)) for _ in range(32)]
            marks.extend([tuple((x>0)-(x<0) for x in g), (1,)*n])
            for k,b in enumerate(marks):
                Q=quad(q,b);L=sum(b[i]*g[i] for i in range(n))/n
                for a in [F(1,2),F(1,3),F(1,7)]:
                    assert a*abs(L)<=eps/lam+lam*a*a*beta*Q
                assert Q/v0>=2*abs(L)/delta-eps/R>=-eps/R
                c=sum(b[i]*r[i] for i in range(n))/n/v0
                assert Q/v0-c*c>=-4*eps/R
                stats['marks']+=1
                if k<3:
                    for s in [-1,1]:
                        a=F(1,3); u=[F(1,2)+s*a*x for x in b]
                        ex=F(0)
                        for t,price in prices.items():
                            w=F(1)
                            for i in range(n):w*=u[i] if t[i] else 1-u[i]
                            ex+=w*price
                        assert ex==F(1,2)+delta/4+s*a*L-lam*a*a*beta*Q
                        assert ex<=P;stats['expectations']+=1
        totals[n]=stats
    print(json.dumps(totals,indent=2,sort_keys=True))

if __name__=='__main__':run()
