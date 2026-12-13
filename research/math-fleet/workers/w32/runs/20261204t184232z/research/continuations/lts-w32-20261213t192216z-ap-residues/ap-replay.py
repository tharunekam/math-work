from itertools import product
from math import gcd, lcm, isqrt, prod
from collections import Counter
import json

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def config(qs):
    b=len(qs); M=lcm(*range(1,b)); D=4*lcm(*range(1,b+1))
    bounds=[sum(2*(qs[i]-1)*(qs[j]-1)*(M//abs(j-i)) for j in range(b) if j!=i) for i in range(b)]
    a=1+4*((max(2*max(bounds),2*max(q-1 for q in qs)**2)+1000)//4)
    while not all(prime(a+i*D) for i in range(b)): a+=4
    Q=[a+i*D for i in range(b)]
    C=Q[:-1]+[Q[-1]+4]
    while not prime(C[-1]): C[-1]+=4
    assert len(set(C))==b
    return M,D,Q,C

def evaluate(qs):
    b=len(qs); M,D,Q,C=config(qs)
    ws=[[prod(P)//p for p in P] for P in [Q,C]]
    options=[list(product(range(1-q,q),repeat=2)) for q in qs]
    G=set(); H={}; L=[set(),set()]; count=0; witness=None
    for d in product(*options):
        if sum(x+y for x,y in d)%2==0:continue
        count+=1
        t=tuple(x*x+y*y for x,y in d); h=[0]*b; g=[]
        for i in range(b):
            for j in range(i+1,b):
                v=d[i][0]*d[j][0]+d[i][1]*d[j][1]; g.append(v)
                h[i]+=M//(j-i)*v; h[j]-=M//(j-i)*v
        g=tuple(g); G.add(t+g); key=t+tuple(h)
        if key not in H:H[key]=(g,d)
        elif witness is None and H[key][0]!=g:
            e=H[key][1]
            if all(max(0,d[i][j],e[i][j])-min(0,d[i][j],e[i][j])<qs[i] for i in range(b) for j in range(2)):
                witness=[list(map(list,e)),list(map(list,d))]
        for k,w in enumerate(ws):
            x=sum(a*v[0] for a,v in zip(w,d)); y=sum(a*v[1] for a,v in zip(w,d)); L[k].add(x*x+y*y)
    assert len(H)==len(L[0]); assert count==(prod((2*q-1)**2 for q in qs)-1)//2
    n=prod(q*q for q in qs)//2
    direct=[]
    if n<=700:
        for k,w in enumerate(ws):
            colors=[[],[]]
            for d in product(*(product(range(q),repeat=2) for q in qs)):
                x=sum(a*v[0] for a,v in zip(w,d)); y=sum(a*v[1] for a,v in zip(w,d)); colors[sum(x+y for x,y in d)%2].append((x,y))
            assert len(colors[0])==len(colors[1])==n and len(set(colors[0]+colors[1]))==2*n
            spec=set(); hist=[]
            for a,bb in [colors,colors[::-1]]:
                h=Counter()
                for x,y in a:
                    f=Counter((x-u)**2+(y-v)**2 for u,v in bb)
                    h[max(f.values())]+=1; spec.update(f)
                hist.append(sorted(h.items()))
            assert spec==L[k]
            direct.append(hist)
    gs=[gcd(*s) for s in L]; assert gs==[1,1]
    side=2
    while side*side<2*n:side+=2
    colors=[[],[]]
    for x,y in product(range(side),repeat=2):colors[(x+y)%2].append((x,y))
    if n<=1500:grid=len({(x-u)**2+(y-v)**2 for x,y in colors[0][:n] for u,v in colors[1][:n]})
    else:grid=len({x*x+y*y for x in range(side) for y in range(side) if (x+y)%2})
    return dict(qs=qs,n=n,M=M,D=D,Q=Q,C=C,words=count,gram=len(G),ap=len(L[0]),control=len(L[1]),gcd=gs,witness=witness,direct=direct,grid=grid,grid_exact=n<=1500)

if __name__=='__main__':
    out=[]
    for qs in [[2,2,2,2],[2,2,3,3],[2,3,3,3],[2,3,4,4],[2,2,2,2,2],[3,3,3,4]]:
        r=evaluate(qs);out.append(r);print(json.dumps(r,separators=(',',':')),flush=True)
    with open('/mnt/data/w32_ap_replay.json','w') as f:json.dump(out,f,separators=(',',':'))
