from math import gcd, prod
from collections import Counter
import json

CASES = [
    [(5,13,0),(17,29,1)],
    [(5,13,0),(17,29,0),(37,41,1)],
    [(5,13,0),(17,29,1),(37,41,1)],
    [(5,13,0),(17,29,0),(37,41,1),(53,61,1)],
    [(5,13,0),(17,29,0),(37,41,0),(53,61,1),(73,89,1)],
    [(5,13,0),(17,29,0),(37,41,0),(53,61,1),(73,89,1),(97,101,1)],
    [(101,109,0),(1009,1013,1)],
    [(5,13,0),(17,29,1),(1009,1013,0),(10037,10061,1)],
]
EXPECTED = [(16,180,256,16),(48,1856,2304,80),(48,1668,2304,80),
            (128,10080,16384,256),(384,137280,147456,1280),
            (1024,810352,1048576,4096),(16,180,256,16),(128,10080,16384,256)]

def bezout(a,b):
    x,X,y,Y=1,0,0,1
    while b:
        q,a,b=a//b,b,a%b
        x,X=X,x-q*X
        y,Y=Y,y-q*Y
    assert a==1
    return x,y

def trunc(a,b):
    return (1 if a>=0 else -1)*(abs(a)//b)

def replay(groups,control):
    T=prod(p*q for p,q,k in groups)
    count=2**len(groups)
    def crt(t,blue):
        coord=[0,0]
        for i,(p,q,k) in enumerate(groups):
            bit=t>>i&1
            coord[k]+=bit*(T//p)*pow(T//p,-1,p)
            coord[k]+=(bit^blue)*(T//q)*pow(T//q,-1,q)
        return tuple(x%T for x in coord)
    RA=[crt(t,False) for t in range(count)]
    RB=[crt(t,True) for t in range(count)]
    directions=[]
    for l in range(2):
        u,v=(prod(p*(q if k==l else 1) for p,q,k in groups if k==axis) for axis in range(2))
        directions.append((u,v,2**sum(k==l for p,q,k in groups)))
    A=[]; B=[]
    for t,(ax,ay) in enumerate(RA):
        used=set()
        for u,v,m in directions:
            x0,y0=bezout(u,v)
            elig=0
            for bx,by in RB:
                d=u*(bx-ax)+v*(by-ay)
                if d%T: continue
                elig+=1
                x,y=x0*(d//T),y0*(d//T)
                step=trunc(v*x-u*y,u*u+v*v)
                x,y=x-step*v,y+step*u
                while (x,y) in used: x,y=x-v,y+u
                used.add((x,y))
                A.append((ax+T*(x+control),ay+T*(y+control),t))
            assert elig==m
        bx,by=RB[t]
        for u,v,m in directions:
            for j in range(1,m//2+1):
                for k in (-j,j): B.append((bx+T*k*u,by+T*k*v,t))
    n=len(A)
    assert n==len(B)==len({(x,y) for x,y,t in A})==len({(x,y) for x,y,t in B})
    assert not {(x,y) for x,y,t in A}&{(x,y) for x,y,t in B}
    palette=set(); content=0; E=0; max_pin=0; min_pin=n
    for x,y,t in A:
        pin=Counter()
        for X,Y,s in B:
            d=(x-X)**2+(y-Y)**2
            D=prod(p if (s^t)>>i&1==0 else q for i,(p,q,k) in enumerate(groups))
            assert gcd(d,T)==D and d%(D*D)==0
            pin[d]+=1
        palette.update(pin)
        content=gcd(content,gcd(*pin))
        E+=sum(m*(m-1)//2 for m in pin.values())
        max_pin=max(max_pin,max(pin.values()))
        min_pin=min(min_pin,len(pin))
    assert max_pin==(1 if control else 2)
    return dict(n=n,K=len(palette),edges=n*n,coll=E,content=content,minPin=min_pin,maxPin=max_pin)

if __name__=='__main__':
    rows=[]
    for G,(n,k,kc,e) in zip(CASES,EXPECTED):
        a,b=replay(G,False),replay(G,True)
        assert (a['n'],a['K'],b['K'],a['coll'],b['coll'])==(n,k,kc,e,0)
        rows.extend([a,b])
    print(json.dumps(rows,indent=2))
