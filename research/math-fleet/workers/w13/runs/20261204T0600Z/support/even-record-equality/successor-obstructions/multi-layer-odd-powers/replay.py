from math import gcd,isqrt,lcm
import json

def tau(n):
    return sum(1 if d*d==n else 2 for d in range(1,isqrt(n)+1) if n%d==0)
def phi(n):
    a=n;p=2
    while p*p<=n:
        if n%p==0:
            a=a//p*(p-1)
            while n%p==0:n//=p
        p+=1
    return a//n*(n-1) if n>1 else a

d,j,b,R,p,L=175,23,741521,2889398129,32055855449,3240717480
A=j; den=2*d+1; H=d*den*L*phi(L)
assert L==lcm(17*360360,A*A) and gcd(R,L)==1 and p%L==R and p>max(b,A,2)
assert all(p%i for i in range(2,isqrt(p)+1))
for h in (0,1,2,7,23):
    B=b+H*h; k=B**d+j;e=(k+2)//den-1
    assert B%2 and e>0 and e%d==0 and den*(e+1)==k+2
    assert (pow(4,d,L)*pow(R,e,L)+k)%L==0
    assert e%phi(L)==66645685
assert 16*tau(A)>j+2
# All-shift smooth test follows for n=0 mod L from gcd(n-s,L)|s.
checks=0; cases=0; quotients=0
for chain in ((3,),(7,),(3,3),(3,5),(5,7),(3,3,3),(5,5,7),(7,3,5)):
    for x in range(2,14):
        for y in range(1,x):
            if gcd(x,y)!=1:continue
            X,Y=x,y; factors=[x+y]; powers=[]
            for ell in chain:
                V=(X**ell+Y**ell)//(X+Y)
                assert V*(X+Y)==X**ell+Y**ell
                assert gcd(V,X+Y)==gcd(ell,X+Y)
                assert V%ell or V%(ell*ell)
                D=V//gcd(V,ell)
                assert all(gcd(D,F)==1 for F in factors)
                assert V>=(X-Y)**(ell-1)
                factors.append(D);powers.append((ell,V));X,Y=X**ell,Y**ell;checks+=1
            m=X+Y;cases+=1
            for a in range(1,31):
                if m%a or factors[0]<=a or any(V<=ell*a for ell,V in powers):continue
                Q=m//a
                assert all(gcd(F,Q)>1 for F in factors)
                quotients+=1
print(json.dumps(dict(d=d,j=j,b=b,R=R,p=p,L=L,H=str(H),phi=phi(L),lower=16*tau(A),budget=j+2,period_checks=5,cases=cases,factor_checks=checks,quotient_checks=quotients),separators=(',',':')))
