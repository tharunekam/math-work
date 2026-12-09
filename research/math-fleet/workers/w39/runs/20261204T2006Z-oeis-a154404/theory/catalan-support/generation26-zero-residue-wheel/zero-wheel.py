from collections import Counter
from fractions import Fraction as Q
from math import gcd, prod
from sympy import factorint

# Factorization is discovery only: every claimed factor is recursively
# certified by the full Lucas criterion, and every product is checked.
proved = {2}
def certify(p):
    if p in proved:
        return
    fac = {int(q):int(e) for q,e in factorint(p-1).items()}
    assert all(1 < q < p and e > 0 for q,e in fac.items())
    assert prod(q**e for q,e in fac.items()) == p-1
    for q in fac:
        certify(q)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fac):
            break
    else:
        raise AssertionError(p)
    proved.add(p)

f=[0,1]
for _ in range(180):
    f.append(f[-1]+f[-2])
ps=set()
for d in range(1,181):
    g=gcd(f[d],f[d+1]-1)
    fac={int(q):int(e) for q,e in factorint(g).items()}
    assert prod(q**e for q,e in fac.items())==g
    for p in fac:
        certify(p)
    ps.update(fac)
ps.discard(2)
assert len(ps)==123
F={}
for p in ps:
    a,b=0,1;vals=[]
    for _ in range(180):
        vals.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):break
    else:raise AssertionError(p)
    assert len(vals)%2==0
    F[p]=vals

# Exact totient sieve; verify the unbounded tail via phi(n)^2>=n/2.
N=10000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for i in range(p,N+1,p):phi[i]-=phi[i]//p
for mult,weights,k,want in [((3,6),(1,1),8,Q(11,4)),((1,2),(33,67),11,Q(6967,2400))]:
    minima=[min((phi[P//gcd(P,m)],P) for P in range(182,N+1,2)) for m in mult]
    for m,(v,_) in zip(mult,minima):
        assert N >= 2*m*v*v # for P>N, phi(P/gcd(P,m))>v
    W=sum(weights)
    tail=sum((Q(2*w,W*v) for w,(v,_) in zip(weights,minima)),Q(0))
    U=[]
    for p,vals in F.items():
        P=len(vals);us=[u for u in range(P) if gcd(u,P)==1]
        assert len(us)==phi[P]
        c=Counter()
        for m,w in zip(mult,weights):
            for u in us:c[vals[m*u%P]]+=w
        assert c[0]==0
        U.append(Q(max(c.values()),W*len(us)))
    top=sorted(U+[tail]*k,reverse=True)[:k]
    bound=sum(top,Q(0))
    assert bound==want and bound<3
    print('multipliers',mult,'weights',weights,'tail minima',minima,'tail',tail,'k',k,'bound',bound)
print('inventory',len(ps),'recursively certified',len(proved))
