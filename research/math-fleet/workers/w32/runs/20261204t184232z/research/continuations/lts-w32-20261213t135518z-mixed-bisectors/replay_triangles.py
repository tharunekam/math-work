from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt, prod
import hashlib, json

SPECS = [
 ('consecutive',[[5],[13]],[0,0]),
 ('consecutive',[[5],[13],[17]],[0,0,0]),
 ('consecutive',[[5],[13],[17],[29]],[0,2,0,0]),
 ('consecutive',[[5],[13],[17],[29],[37]],[1,1,1,1,1]),
 ('consecutive',[[5],[13],[17],[29],[37],[41]],[1,1,1,1,1,1]),
 ('separated',[[5],[101],[1009]],[0,0,0]),
 ('separated',[[5],[101],[1009],[10009]],[0,0,0,0]),
 ('separated',[[5],[101],[1009],[10009],[100049]],[0,0,0,0,0]),
 ('separated',[[5],[101],[1009],[10009],[100049],[1000033]],[0,0,0,0,0,0]),
 ('separated-pairs',[[101,109],[1009,1013],[10009,10037]],[0,0,0]),
 ('separated-pairs',[[101,109],[1009,1013],[10009,10037],[100049,100057]],[0,0,0,0]),
 ('separated-pairs',[[101,109],[1009,1013],[10009,10037],[100049,100057],[1000033,1000037]],[0,0,0,0,0]),
]

def norm(x):
    return x[0]*x[0]+x[1]*x[1]

def sub(a,b):
    return a[0]-b[0],a[1]-b[1]

def multiply(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]

def gaussian(p):
    assert p%4==1 and all(p%d for d in range(2,isqrt(p)+1))
    return next((a,isqrt(p-a*a)) for a in range(1,isqrt(p)+1) if a*a+isqrt(p-a*a)**2==p)

def rotate(z,t):
    for _ in range(t):
        z=(-z[1],z[0])
    return z

def build(groups,phase):
    P=prod(p for g in groups for p in g)
    local=[]
    for group,t in zip(groups,phase):
        z=(1,0)
        for p in group:
            z=multiply(z,gaussian(p))
        q=prod(group)
        assert norm(z)==q
        u=(z[0]*(P//q),z[1]*(P//q))
        v=rotate((u[0],-u[1]),t)
        local.append(((0,0),u,v))
    k=len(groups)
    remove=(1,)*k if k%2 else (2,2)+(0,)*(k-2)
    words=[]
    for tags in product(range(3),repeat=k):
        if tags==remove:
            continue
        zz=[a[t] for a,t in zip(local,tags)]
        words.append((tags,(sum(a[0] for a in zz),sum(a[1] for a in zz))))
    cx=sum(a[0]+b[0] for _,a,b in local)
    cy=sum(a[1]+b[1] for _,a,b in local)
    R9=max((3*z[0]-cx)**2+(3*z[1]-cy)**2 for _,z in words)
    A=[z for t,z in words if sum(x!=0 for x in t)%2==0]
    B=[z for t,z in words if sum(x!=0 for x in t)%2==1]
    assert len(A)==len(B)==(3**k-1)//2 and len(set(A+B))==len(A)+len(B)
    return words,A,B,R9,P

def energy(X,Y,ps,R9):
    pairpins=defaultdict(list)
    E=maxfiber=0
    for a in X:
        rows=defaultdict(list)
        for j,b in enumerate(Y):
            rows[norm(sub(a,b))].append(j)
        for js in rows.values():
            m=len(js)
            maxfiber=max(maxfiber,m)
            E+=m*(m-1)//2
            for i,j in combinations(js,2):
                pairpins[i,j].append(a)
    repeats=positiveI=parameters=0
    for (i,j),pins in pairpins.items():
        h=sub(Y[j],Y[i]);g=gcd(*h);u=(h[0]//g,h[1]//g)
        J=prod(p for p in ps if g%p==0)
        I=prod(p for p in ps if g%p==0 and any(norm(sub(a,Y[i]))%p==0 and any(x%p for x in sub(a,Y[i])) for a in pins))
        positiveI+=I>1
        assert norm(u)%I==0 and norm(h)%(J*J*I)==0
        M=len(pins)
        if M<=1:
            continue
        repeats+=1
        C=M*(M-1)//2
        ts=[]
        for a in pins:
            h0=sub(a,pins[0]);t=h0[1]//u[0] if u[0] else -h0[0]//u[1]
            assert h0==(-t*u[1],t*u[0])
            ts.append(t)
        rhs=(9*I)**C
        for p in ps:
            counts=Counter((a[0]%p,a[1]%p) for a in pins)
            Cq=sum(m*(m-1)//2 for m in counts.values())
            assert Cq==sum((s-t)%p==0 for s,t in combinations(ts,2))
            rhs*=p**(2*Cq)
            parameters+=1
        assert (4*R9)**C>=rhs
    assert E==sum(map(len,pairpins.values()))
    return dict(E=E,maxFiber=maxfiber,maxM=max(map(len,pairpins.values()),default=0),repeats=repeats,secantChecks=len(pairpins),positiveI=positiveI,productChecks=repeats,parameterChecks=parameters)

def run(groups,phase):
    words,A,B,R9,P=build(groups,phase)
    n=len(A);k=len(groups);ps=[p for g in groups for p in g]
    D=Counter();V=set();profiles=set();minhit=k;maxhit=0
    for a,b in product(A,B):
        h=sub(a,b);s=norm(h);D[s]+=1;V.add(h);V.add((-h[0],-h[1]))
        hit=[]
        for group in groups:
            q=prod(group);count=sum(s%p==0 for p in group)
            assert count in (0,len(group))
            hit.append(count>0)
            if all(x%q==0 for x in h):
                assert s%(q*q)==0
        assert any(hit)
        profiles.add(tuple(hit));minhit=min(minhit,sum(hit));maxhit=max(maxhit,sum(hit))
    assert gcd(*D)==1
    U=(7**k-(-1)**k)//2
    assert U-2*n<=len(V)<=U
    L=[z for t,z in words];grid=[(x,y) for y in range(isqrt(2*n-1)+1) for x in range(isqrt(2*n-1)+1)]
    ga=[a for a in grid if sum(a)%2==0][:n];gb=[a for a in grid if sum(a)%2==1][:n]
    return dict(phases=phase,n=n,edges=n*n,K=len(D),V=len(V),vectorUpper=str(U),gcd='1',radius9=str(R9),subperiod=R9<9*P*P,profileCount=len(profiles),minHit=minhit,maxHit=maxhit,blockChecks=k*n*n,primeChecks=len(ps)*n*n,A=energy(A,B,ps,R9),B=energy(B,A,ps,R9),lexK=len({norm(sub(a,b)) for a,b in product(L[:n],L[n:])}),gridK=len({norm(sub(a,b)) for a,b in product(ga,gb)}))

if __name__=='__main__':
    out=[]
    for name,groups,phase in SPECS:
        base=[0]*len(phase)
        out.append(dict(name=name,groups=groups,base=run(groups,base),chosen=run(groups,phase) if phase!=base else None))
    print(json.dumps(out,sort_keys=True,separators=(',',':')))
