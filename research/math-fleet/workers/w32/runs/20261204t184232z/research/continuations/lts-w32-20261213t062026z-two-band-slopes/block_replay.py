"""Independent exact physical replay and compact-band autocorrelation tests."""
from collections import Counter
from math import gcd, prod
from itertools import product
import json


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def norm(a):
    return a[0]**2+a[1]**2


def delta(a,b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2


def factors(d):
    out=[]
    for signs in product((0,1),repeat=d):
        q=[1]
        for b,s in zip((2,3,5,7),signs):
            u,v=(b,1) if s else (1,b)
            r=[0]*(len(q)+1)
            for j,c in enumerate(q):
                r[j]+=u*c
                r[j+1]+=v*c
            q=r
        out.append(q)
    return out


G=(1,0)
for p in ((22,23),(28,15),(10,3),(10,1),(3,2),(2,1)):
    G=mul(G,p)
GC=G[0],-G[1]


def run(d,k,mode):
    hs=factors(d)
    h=len(hs)
    L=d+1 if mode=='compact' else 2*d+3
    shifts=[L*(2**j-1) if mode=='sidon' else j*L+((1 if j%2 else -1) if mode=='jitter' and 0<j<k else 0) for j in range(k+1)]
    D=shifts[-1]+d
    powers=[(1,0)]
    for _ in range(D):
        powers.append(mul(powers[-1],GC))
    def ev(c):
        w=(0,0)
        for j in range(D,-1,-1):
            p=powers[D-j]
            w=add(mul(w,G),(p[0]*c[j],p[1]*c[j]))
        return w
    A,B=[],[]
    for word in product(range(h+1),repeat=k):
        base=[0]*(D+1)
        for j,t in enumerate(word):
            if t:
                base[shifts[j]:shifts[j]+d+1]=hs[t-1]
        for e in (0,1):
            c=base[:]
            if e:
                c[shifts[k]:shifts[k]+d+1]=hs[0]
            (B if (k-word.count(0)+e)%2 else A).append((ev(c),tuple(c),word.count(0)))
    n=len(A)
    assert n==len(B) and len({p[0] for p in A+B})==2*n
    unit=norm(ev(hs[0]+[0]*(D-d)))
    labels=set()
    g0=0
    sigs={} if mode=='compact' else None
    inv={} if mode=='compact' else None
    diffs=set() if mode=='compact' else None
    fb=[Counter() for _ in B]
    lo,hi,extras,witnesses,peak=n,0,0,0,0
    def update(c,p):
        required=k+1+(h-1)*p[2]
        z=c[unit]
        assert z>=required
        return z,required,max(c.values())
    for a in A:
        fa=Counter()
        for j,b in enumerate(B):
            v=delta(a[0],b[0]); assert v>0
            labels.add(v);g0=gcd(g0,v)
            fa[v]+=1;fb[j][v]+=1
            if mode=='compact':
                dv=tuple(x-y for x,y in zip(a[1],b[1]))
                if dv not in diffs:
                    diffs.add(dv)
                    sig=tuple(sum(x*y for x,y in zip(dv,dv[j:])) for j in range(D+1))
                    assert sigs.setdefault(sig,v)==v and inv.setdefault(v,sig)==sig
        z,req,mx=update(fa,a)
        lo=min(lo,z);hi=max(hi,z);extras+=z-req;witnesses+=req;peak=max(peak,mx)
    for c,b in zip(fb,B):
        z,req,mx=update(c,b)
        lo=min(lo,z);hi=max(hi,z);extras+=z-req;witnesses+=req;peak=max(peak,mx)
    row=dict(d=d,k=k,mode=mode,n=n,edges=n*n,palette=len(labels),degree=D,
             designated_min=lo,designated_max=hi,designated_extra_directed=extras,
             designated_witness_directed=witnesses,max_pinned=peak,
             raw_subperiod=max(norm(p[0]) for p in A+B)<norm(G)**(2*D),spectrum_gcd=str(g0))
    if mode=='compact':
        C=prod(b+1 for b in (2,3,5,7)[:d]);q=h*h+h+1
        assert len(diffs)>=q**k
        assert len(labels)**2*(2*(D+1)*C)**2*2**D>=q**(2*k)
        row.update(actual_distinct_differences=len(diffs),local_difference_alphabet=q,
                   exact_autocorrelation_decoding=True)
    return row


if __name__=='__main__':
    rows=[]
    for d,k in ((1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(3,1),(3,2),(4,1),(4,2)):
        for mode in (('AP','compact') if k==1 else ('AP','jitter','sidon','compact')):
            rows.append(run(d,k,mode))
    rows.append(run(1,6,'compact'))
    print(json.dumps(dict(classification='RESEARCH_ONLY',rows=rows,total_edges=sum(r['edges'] for r in rows)),indent=2))
