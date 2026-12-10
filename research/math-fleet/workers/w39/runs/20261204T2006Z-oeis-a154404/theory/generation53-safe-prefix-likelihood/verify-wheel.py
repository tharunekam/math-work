from itertools import product
from math import isqrt, prod
from fractions import Fraction as Q
import json
rows=[(13,28,(7,),(1,),8),(29,14,(7,),(2,),28),(211,42,(7,),(3,),52),(421,84,(7,),(4,),363),(11,10,(5,),(3,),10),(31,30,(5,),(4,),23),(141961,140,(5,7),(2,5),1),(79,78,(13,),(1,),8),(233,52,(13,),(2,),89),(521,26,(13,),(3,),500),(859,78,(13,),(4,),841),(135721,156,(13,),(5,),17714),(131,130,(5,13),(1,6),20),(1951,390,(5,13),(1,7),828),(2081,130,(5,13),(1,8),2078),(2731,390,(5,13),(1,9),59),(24571,130,(5,13),(1,10),19604),(866581,390,(5,13),(1,11),44308),(37928281,390,(5,13),(1,12),14591588)]
L=5460
# Primary: trial primality, complete period tables, brute u grid.
tables=[]
for p,P,*_ in rows:
    assert all(p%d for d in range(2,isqrt(p)+1))
    a,b=0,1; seq=[]
    while True:
        seq.append(a); a,b=b,(a+b)%p
        if (a,b)==(0,1):break
    assert len(seq)==P and 6*L%P==0
    tables.append(seq)
primary={}
for u in range(1,L,12):
    if any(u%q==0 for q in (5,7,13)):continue
    x={q:u%q for q in (5,7,13)}
    actual=tuple(i for i,(p,P,s,v,z) in enumerate(rows) if tables[i][6*u%P]==z)
    expect=tuple(i for i,(p,P,s,v,z) in enumerate(rows) if tuple(x[q] for q in s)==v)
    assert actual==expect
    primary[u]=actual
# Independent predicate calculation: doubling, Eratosthenes and proper divisors.
def fib(n,p):
    if not n:return 0,1
    a,b=fib(n//2,p); c=a*(2*b-a)%p; d=(a*a+b*b)%p
    return (d,(c+d)%p) if n%2 else (c,d)
N=isqrt(max(r[0] for r in rows)); sieve=bytearray(b'\1')*(N+1); sieve[:2]=b'\0\0'
for d in range(2,isqrt(N)+1):
    if sieve[d]:sieve[d*d:N+1:d]=b'\0'*((N-d*d)//d+1)
for p,P,*_ in rows:
    assert all(p%d for d in range(2,isqrt(p)+1) if sieve[d])
    assert fib(P,p)==(0,1) and all(fib(d,p)!=(0,1) for d in range(1,P) if P%d==0)
def crt(res,mods):
    M=prod(mods)
    return sum(r*(M//m)*pow(M//m,-1,m) for r,m in zip(res,mods))%M
secondary={}; nu_fail=Q(0); nu_success=Q(0); max_density=Q(0); count=0
for x7,x5,x13 in product(range(1,7),range(1,5),range(1,13)):
    u=crt((1,x7,x5,x13),(12,7,5,13))
    secondary[u]=tuple(i for i,(p,P,s,v,z) in enumerate(rows) if fib(6*u,p)[0]==z)
    if x7 not in (5,6) or x5 in (3,4) or (x7==5 and x5==2):continue
    density=Q(3)*(4 if x7==5 else 2)
    if x5==1:nu_fail+=density/288
    elif x13>=6:
        density*=Q(12,7);nu_success+=density/288; max_density=max(max_density,density);count+=1
assert primary==secondary and len(primary)==288
success=[u for u,h in primary.items() if not h]; exclusive=[sum(h==(i,) for h in primary.values()) for i in range(len(rows))]
assert len(success)==count==7 and min(exclusive)>0 and nu_fail==Q(3,4) and nu_success==Q(1,4) and max_density==Q(72,7)
M=2*prod(r[0] for r in rows);R=crt([1]+[r[4] for r in rows],[2]+[r[0] for r in rows]);u=min(success)
assert all((R-fib(6*u,p)[0])%p for p,*_ in rows) and R%2==1
print(json.dumps(dict(primes=len(rows),assignments=len(primary),predicate_checks=len(rows)*len(primary),exclusive_counts=exclusive,successes=len(success),first_failure=str(nu_fail),distorted_success=str(nu_success),success_density_cap=str(max_density),certified=str(nu_success/max_density),u=u,R=str(R),M=str(M)),sort_keys=True))
