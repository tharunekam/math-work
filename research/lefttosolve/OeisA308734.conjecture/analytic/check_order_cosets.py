from collections import Counter
from math import isqrt


def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]


def order_set(g,p):
    a=[1]; x=g%p
    while x!=1:
        a.append(x); x=x*g%p
    return a


def cube_floor(m):
    t=0
    while (t+1)**3<=m: t+=1
    return t


checks=0; strict=0; branches=Counter()
# Exact full-period convolution; scaling the shapes and n is included.
for p in primes(1000):
    if p<=5 or p%4!=3: continue
    U,V=order_set(9,p),order_set(25,p)
    h,j=sorted((len(U),len(V)),reverse=True); t=cube_floor(j)
    A=t*t; T=2*A//3
    for u in (1,4,16):
        for v in (1,4,16):
            c=Counter((u*x+v*y)%p for x in U for y in V)
            assert c[0]==0
            for n in range(p):
                N=c[n]
                if j<8:
                    assert N<=j
                    branches['small']+=1
                elif (t-1)*j+A-1<p:
                    assert A*t<=j<=h and A<=j and T* A+T*(T-1)//2<t**4
                    assert 2*T>=A and T<p
                    deg=(t-1)*(h+j)+A-1
                    assert N*T<=deg
                    if deg<T*j: strict+=1
                    branches['polynomial']+=1
                else:
                    assert p**3<=j**4 and N<=j
                    branches['large']+=1
                # universal sum bound expressed separately on its applicable branch
                if j<8 or (t-1)*j+A-1<p:
                    assert (N**3)*j <= 216*h**3
                else:
                    assert N**4*p**3<= (h*j)**4
                checks+=1
print('actual base/shape/residue cases:', checks, dict(branches))
print('cases with polynomial bound strictly below trivial:',strict)
# Verify all integer parameter inequalities on a wide range, independently of primes.
for j in range(8,100001):
    t=cube_floor(j); A=t*t; T=2*A//3
    assert t**3<=j<(t+1)**3
    assert T*A+T*(T-1)//2<t**4
    assert 2*T>=A and A*t<=j
    assert (t-1)*j+A-1<=t*j
    assert 8*j<27*t**3
print('integer parameter cases:',100001-8)
# Independent exact count on nontrivial coset intersections.
# Find p=1 mod h with p>h^(4/3), and a subgroup of order h.
for h in (125,343,729,1331):
    t=cube_floor(h); A=t*t; T=2*A//3; deg=2*(t-1)*h+A-1
    p=next(p for p in primes(50000) if (p-1)%h==0 and p>(t-1)*h+A-1 and p%4==3)
    g=next(pow(a,(p-1)//h,p) for a in range(2,p) if len(order_set(pow(a,(p-1)//h,p),p))==h)
    U=order_set(g,p)
    maximum=0
    for v in (1,2,3,7,11):
        c=Counter((x+v*y)%p for x in U for y in U)
        for n,N in c.items():
            if n!=0:
                assert N*T<=deg
                maximum=max(maximum,N)
    print('general subgroup test:',p,h,'max:',maximum,'bound:',deg//T,'trivial:',h)
