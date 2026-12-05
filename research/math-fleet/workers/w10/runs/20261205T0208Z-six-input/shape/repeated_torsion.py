from fractions import Fraction as F
from math import isqrt
from itertools import product
import json
def bound(B,C,x):
    beta,gamma=F(1,B),F(1,C)
    t=beta*gamma
    return 4*t*(1+beta/x)*(1+gamma/x)/(x*(1-t/(x*x))**2)
assert bound(3,4,1)==F(80,121) and bound(2,5,1)==F(8,9)
assert bound(1,11,1)==F(24,25) and bound(1,2,4)==F(720,961)
models=[];positive=[]
for B,C in [(1,c) for c in range(2,11)]+[(2,3),(2,4)]:
    for A in range(C+1,(B-C)**2+1):
        if (B-C)**2%A:continue
        models.append([B,C,A])
        for x in [1,2,3]:
            alpha,beta,gamma=F(1,A),F(1,B),F(1,C)
            U=x+alpha;t=(beta-alpha)*(gamma-alpha)
            z=4*t*U*(x+beta)*(x+gamma)/(U*U-t)**2-alpha
            P=(z*A+1)*((B*C*x*x-1)*A+2*B*C*x+B+C)**2-4*(A-B)*(A-C)*(A*x+1)*(B*x+1)*(C*x+1)
            assert P==0
            if z.denominator==1 and z>0:positive.append([B,C,A,x,int(z)])
assert positive==[[1,4,9,1,1]] and len(models)==15
def add(p,q):
    if p is None:return q
    if q is None:return p
    x,y=p;u,v=q
    if x==u and y==-v:return None
    m=F(v-y,u-x) if x!=u else F(3*x*x-118*x+864,2*y)
    z=m*m+59-x-u;return z,m*(x-z)-y
classes=[(a,b,c) for a,b,c in product([1,2,3,6],[1,-1,3,-3,5,-5,15,-15],
                                        [1,-1,2,-2,5,-5,10,-10]) if a*b*c>0 and isqrt(a*b*c)**2==a*b*c]
def local(ds,M):
    maps=[]
    for d in ds:
        table={}
        for i in range(M):
            k=d*i*i%M
            table[k]=table.get(k,False) or bool(i%2)
        maps.append(table)
    for v in range(M):
        for r,primitive in maps[0].items():
            s=(r-27*v*v)%M;t=(r-32*v*v)%M
            if s in maps[1] and t in maps[2] and (primitive or v%2 or maps[1][s] or maps[2][t]):return True
    return False
selmer=[d for d in classes if local(d,64)]
assert len(classes)==16 and set(selmer)=={(1,1,1),(2,5,10),(3,-15,-5),(6,-3,-2)}
orders={p:1+sum((y*y-x*(x-27)*(x-32))%p==0 for x,y in product(range(p),repeat=2)) for p in (7,11)}
assert orders=={7:12,11:12}
P=(F(72),F(360));T=(F(0),F(0));grp=set();s=None
for i in range(6):
    grp.add(s);grp.add(add(s,T));s=add(s,P)
assert s is None and len(grp)==12 and add(add(P,P),P)==(32,0)
abscissas=sorted({F(p[0]-36,36) for p in grp if p})
assert [n for n in abscissas if n>0]==[1]
print(json.dumps(dict(coefficient_models=models,mark_tests=3*len(models),
 positive=positive,raw_squareclasses=len(classes),mod64_survivors=selmer,
 good_reduction_orders=orders,all_finite_rational_abscissas=list(map(str,abscissas))),indent=2))
