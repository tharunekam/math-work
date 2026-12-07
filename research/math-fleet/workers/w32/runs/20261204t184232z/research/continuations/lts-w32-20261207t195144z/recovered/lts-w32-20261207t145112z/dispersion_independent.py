"""Independent Fraction and integer replay of all 22 physical scopes and cyclic root windows."""
from fractions import Fraction as F
from math import prod
from itertools import combinations, product
from collections import defaultdict, Counter
import json

def roots():
    windows=detTests=0
    for q in list(range(1,49))+[60,72,84,105,120,210]:
        M=q*q
        groups=defaultdict(list)
        for y in range(M):groups[pow(y,2,M)].append(y)
        for group in groups.values():
            repeated=[x+j*M for j in range(10) for x in group]
            for t in range(3,10):
                e=sum(j//2 for j in range(t));d=t*(t-1)//2;z=M**e
                spans=[repeated[j+t-1]-repeated[j] for j in range(len(group))]
                assert min(spans)**d>=z
                assert prod(b-a for a,b in combinations(repeated[:t],2))%z==0
                windows+=len(spans);detTests+=1
    return dict(windows=windows,detTests=detTests)

def scopes():
    ans=[]
    for U,V,r,sym in [(5,101,10,False),(5,1009,10,False),(7,1009,32,False),(5,257,16,True)]:
        q=U*V;a=(3*V*V-U*U)//2;b=(3*V*V+U*U)//2
        x=[-2,-1,0,1,2] if sym else [0,1,2]
        h=[-a,-b,0,b,a] if sym else [0,b,a]
        phases=[1,1,0,1,1] if sym else [0,1,1]
        ans.append((f'conic_{U}_{V}_{r}_{str(sym).lower()}',r,q,x,h,phases))
    for i in range(18):
        m=4+i%7;r=4+2*(i%5);q=[1,2,6,30,210,2310][i%6]
        x=[j+j//3*(i%4) for j in range(m)]
        h=[q*(j%3-1)*(0 if i%3==0 else 10**(i%5+1))+(j%2 if i%4==0 else j*j+3*i*j)%q for j in range(m)]
        ph=[(j*j+i*j+i)%2 for j in range(m)]
        ans.append((f'structured_{i}',r,q,x,h,ph))
    return ans

def run(s):
    label,r,q,x,h,ph=s;R=r-1;Q=8*R*R;W=max(x)-min(x);m=len(x)
    pts=[[],[]]
    for j,k in product(range(m),range(r)):
        pts[(k+ph[j])%2].append((x[j],F(h[j],q)+k,j,k))
    assert len(pts[0])==len(pts[1]);n=len(pts[0])
    palette=set();farPairs=energyTests=highIntersectionTests=nontrivialLow=lowMax=highMax=0
    for side in (0,1):
        for a in pts[side]:
            entries=[]
            for b in pts[1-side]:
                dx=abs(a[0]-b[0]);dy=abs(a[1]-b[1]);D=dx*dx+dy*dy
                assert D>0 and D.denominator==dy.denominator**2
                entries.append((D,dx,dy,b[2]))
                if side==0:palette.add(D)
            for t in (3,4,5,7,9):
                k=t if t%2 else t-1
                g=defaultdict(list)
                for e in entries:
                    if e[2]**k>=W**(2*k)*Q:g[e[0]].append(e)
                N=sum(map(len,g.values()));E=sum(len(v)**2 for v in g.values());farPairs+=N
                assert E<=4*(t-1)*N+m*(m-1)
                assert N*N<=len(g)*E
                hits=Counter()
                for D,v in g.items():
                    den=v[0][2].denominator
                    assert all(e[2].denominator==den for e in v)
                    if den<=Q:
                        hset={e[2] for e in v};assert len(hset)<=t-1 and len(v)<=4*(t-1)
                        lowMax=max(lowMax,len(v));nontrivialLow+=len(hset)>1
                    else:
                        assert len({e[3] for e in v})==len(v);highMax=max(highMax,len(v))
                        for e,f in combinations(v,2):
                            if e[1]!=f[1]:hits[tuple(sorted((e[3],f[3])))]+=1;highIntersectionTests+=1
                assert all(v<=1 for v in hits.values());energyTests+=1
    return dict(label=label,n=n,palette=len(palette),pairs=n*n,farPairs=farPairs,energyTests=energyTests,highIntersectionTests=highIntersectionTests,nontrivialLow=nontrivialLow,lowMax=lowMax,highMax=highMax)

if __name__=='__main__':
    results=[run(s) for s in scopes()]
    keys=('pairs','farPairs','energyTests','highIntersectionTests','nontrivialLow')
    print(json.dumps(dict(results=results,root=roots(),totals={k:sum(r[k] for r in results) for k in keys}),indent=2))
