from math import gcd, isqrt
from functools import reduce
from operator import mul
import json

def primes(n):
    return [x for x in range(2,n+1) if all(x%d for d in range(2,isqrt(x)+1))]
def v(p,n):
    assert n>0
    e=0
    while n%p==0:
        n//=p; e+=1
    return e

def tau(n):
    assert n>0
    return sum(1+(i*i!=n) for i in range(1,isqrt(n)+1) if n%i==0)

def crt(a,m,b,n):
    assert gcd(m,n)==1
    return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n),m*n

checks=0
for q in primes(101):
    if q<5: continue
    a=(q-1)//2; k=2*q; d=2*q**a
    for j in range(1,10001):
        w=v(q,j); e=v(q,j+d-k)
        # Factor only the q-free part: the profile itself can be huge.
        t=2*(e+1)*tau(j//q**w)
        assert t<=j+2 and (j<=k or t<=j)
        if j==k: assert t==j+2
        checks+=1
    for h in range(2,201):
        assert 48*(h+2)**2<=q*q*(q**h+6)
# Actual prime in the prescribed reduced progression, with four external failure primes.
q=5; a=2; k=10; d=50; W=360360; E=3
M=(W//5)*5**E; U=M//5**E
b,m=crt(-1,5**(E-a),(-pow(pow(5,a-1,U//2),-1,U//2))%(U//2),U//2)
# p = -q^(1-a) modulo U/2.
assert (d*b+k)%U==0 and (d*b+k-(k-d))%(5**E)==0
extra=[19,23,29,31]
for ell in extra: b,m=crt(b,m,pow(d,-1,ell),ell)
assert gcd(b,m)==1
for i in range(1000):
    p=b+i*m
    if p>5 and all(p%z for z in range(2,isqrt(p)+1)):
        break
else: raise RuntimeError('no trial-division-certified example found')
n=d*p+k
assert n%W==0 and n%U==0 and n%5**E==(k-d)%5**E
assert all((d*p-1)%ell==0 for ell in extra)
assert 2**len(extra)>k+3
for j in range(1,10001):
    assert 2*tau(gcd(n-j,M))<=j+2
    if j>k: assert 2*tau(gcd(n-j,M))<=j
print(json.dumps({'profile_checks':checks,'q_primes':[q for q in primes(101) if q>=5],'power_checks':len([q for q in primes(101) if q>=5])*199,'example':{'q':q,'p':p,'n':n,'r':d*p,'k':k,'M':M,'extra':extra,'prime_trial_limit':isqrt(p),'progression_modulus':m,'progression_residue':b,'predecessor':d*p-1,'lower_tau':2**len(extra)},'gcd_checks':10000},indent=2))
