from math import prod
from fractions import Fraction as Q

def mat(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def luc(n):
    a=(1,0,0,1);b=(1,1,1,0)
    while n:
        if n%2:a=mat(a,b)
        b=mat(b,b);n//=2
    return a[0]+a[3]

def factor_trial(n):
    ans=[];p=2
    while p*p<=n:
        while n%p==0:ans.append(p);n//=p
        p+=1 if p==2 else 2
    if n>1:ans.append(n)
    return ans

assert factor_trial(luc(15))==[2,2,11,31]
for l in [7,11,13]:
    # Factor known quotient via small candidate primes, then certify final factors.
    n=luc(15*l)//luc(15);ps=[]
    for p in [11,29,71,79,131,199,211,331,521,859,911,1951,2081,2731,9901,21211,24571,39161,767131,866581,37928281,51164521,1550853481]:
        if n%p==0:
            assert factor_trial(p)==[p];n//=p;ps.append(p)
    assert n==1 and prod(ps)*luc(15)==luc(15*l)
    assert len(ps)<(2 if l==7 else 1)*(l-1)
    print(l,len(ps))
sieve=[True]*100001;sieve[0]=sieve[1]=False
for p in range(2,317):
    if sieve[p]:
        for k in range(p*p,len(sieve),p):sieve[k]=False
for l in [17,19,23,29,31]:
    ps=[p for p in range(2,len(sieve)) if sieve[p] and p%(2*l)==1 and p%5 in (1,4)]
    assert len(ps)>=l-1 and prod(ps[:l-1])*luc(15)>luc(15*l)
    print(l,'zero-charge bound')
assert Q(1776)>Q(1619,1000)**15*Q(37,36)**2
print('independent replay passed')
