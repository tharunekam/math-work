from itertools import product, combinations
from math import gcd, isqrt
from collections import Counter
import json

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0]*a[0]+a[1]*a[1]
def weights(slopes,t):
    g=[(1+a*t,b*t) for a,b in slopes]
    w=[]
    for j in range(len(g)):
        p=(1,0)
        for k,v in enumerate(g):
            if j!=k:p=mul(p,v)
        w.append(p)
    return g,w

def signed_words(qs):
    for d in product(*(range(1-q,q) for q in qs for _ in range(2))):
        if sum(d)%2 and next(x for x in d if x)!=abs(next(x for x in d if x)): # first nonzero negative
            yield d

def label(w,d):
    x=y=0
    for j,(a,b) in enumerate(w):
        c,e=d[2*j:2*j+2];x+=a*c-b*e;y+=b*c+a*e
    return x*x+y*y

def pts(w,qs):
    A=[];B=[]
    for d in product(*(range(q) for q in qs for _ in range(2))):
        z=(0,0)
        for j,v in enumerate(w):z=add(z,mul(v,d[2*j:2*j+2]))
        (B if sum(d)%2 else A).append(z)
    if len(A)>len(B):A.remove((0,0))
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    return A,B

def digest(D):
    h=0; M=2**127-1
    for v in sorted(D):h=(h*1000003+v)%M
    return str(h)

def evaluate(slopes,qs,t,words,formal,check=False):
    g,w=weights(slopes,t); Q=[norm(v) for v in g]
    if any(gcd(a,b)!=1 for a,b in combinations(Q,2)):return None
    if any(m<=8*(q-1)**2 for m,q in zip(Q,qs)):return None
    A,B=pts(w,qs);P=1
    for m in Q:P*=m
    R2=max(map(norm,A+B))
    if R2>=P:return None
    D={label(w,d) for d in words};assert 0 not in D
    G=0
    for d in D:G=gcd(G,d)
    assert G==1
    rec=dict(slopes=slopes,qs=qs,t=t,Q=Q,n=len(A),K=len(D),formal=formal,ratio=round(len(D)/formal,8),P=str(P),R2=str(R2),hash=digest(D))
    if check:
        edges=Counter();a_max=b_max=0
        for a in A:
            c=Counter(norm((a[0]-b[0],a[1]-b[1])) for b in B);edges.update(c);a_max=max(a_max,max(c.values()))
        for b in B:
            c=Counter(norm((a[0]-b[0],a[1]-b[1])) for a in A);b_max=max(b_max,max(c.values()))
        assert set(edges)==D and sum(edges.values())==len(A)*len(B)
        rec.update(a_max=a_max,b_max=b_max,energy=str(sum(v*v for v in edges.values())))
    return rec

def main():
    templates=[[(1,1),(1,2),(2,1)],[(1,1),(2,2),(3,3)],[(1,1),(1,3),(3,1)],[(1,1),(2,1),(3,2)],[(1,2),(2,3),(3,1)],[(1,1),(2,-1),(3,1)],[(0,1),(1,1),(2,1)],[(1,1),(2,3),(3,5)],[(1,1),(1,2),(1,3)],[(1,1),(2,2),(2,-1)],[(1,2),(2,1),(3,3)],[(1,1),(2,1),(3,1),(4,1)]]
    output=[]
    for slopes in templates:
        for qs in ([[3,3,3],[2,3,4],[3,4,4]] if len(slopes)==3 else [[2,2,2,2],[2,2,3,3]]):
            words=list(signed_words(qs)); ws=[weights(slopes,t)[1] for t in range(2*len(slopes)-1)]
            formal=len({tuple(label(w,d) for w in ws) for d in words})
            records=[]
            for t in range(1,41):
                rec=evaluate(slopes,qs,t,words,formal)
                if rec:records.append(rec)
            if not records:continue
            best=min(records,key=lambda r:(r['K'],r['t']));last=records[-1]
            for r in [best,last] if best['t']!=last['t'] else [best]:
                output.append(evaluate(slopes,qs,r['t'],words,formal,True))
    print(json.dumps(output,separators=(',',':')))
if __name__=='__main__':main()
