from math import gcd,isqrt,prod
from itertools import product
from collections import Counter
from sympy import isprime,factorint
from sympy.ntheory.modular import crt
import json
W=360360;M0=32*45045;Q=(17,19,31,37,41);M=M0*prod(Q)
T=720720

def tau(n): return sum(1+(d*d!=n) for d in range(1,isqrt(n)+1) if n%d==0)
cut=18429
v0=[0]+[2*tau(gcd(j,M0)) for j in range(1,cut+1)]
roots=[a for a in range(1,65536,2) if pow(a,4,65536)==17]
t=131
w=next(a for a in range(t,T,720) if gcd(a,W)==1 and (3*pow(70*a,60+(a-1)%60,W)+2*pow(a,4,W)-2)%W==0)
arr=[]
for p in Q:
    seen={}
    for a in range(1,p):seen.setdefault((3*pow(70*a,(t-1)%(p-1)+(p-1),p)+2*pow(a,4,p)-2)%p,a)
    arr.append(seen)
for cs in product(*arr):
    if all(v0[j]*2**sum(j%p==c for p,c in zip(Q,cs))<=j+2 for j in range(1,cut+1)):break
else:raise RuntimeError('no cell')
root=next(a for a in roots if a%16==t%16)
mod=[T//16,65536,*Q];res=[w%(T//16),root,*[a[c] for a,c in zip(arr,cs)]]
a,L=map(int,crt(mod,res));assert gcd(a,L)==1

def cert(l):
    fs=factorint(l-1)
    if max(fs)>10**8:return None
    for p in fs:
        if any(p%d==0 for d in range(2,isqrt(p)+1)):return None
    for b in range(2,100):
        if pow(b,l-1,l)==1 and all(gcd(pow(b,(l-1)//p,l)-1,l)==1 for p in fs):
            return {"base":b,"factorization":{str(p):int(e) for p,e in fs.items()}}
for k in range(1000):
    l=a+k*L
    if not isprime(l):continue
    c=cert(l)
    if c:break
else:raise RuntimeError('no certificate')
assert pow(l,4,65536)==17
assert (3*pow(70*l,l-1,W)+2*pow(l,4,W)-2)%W==0
nmod=(3*pow(70*l,l-1,M)+2*pow(l,4,M)-2)%M
assert all(nmod%p==v for p,v in zip(Q,cs));assert nmod%M0==0
assert all(2*tau(gcd(nmod-j,M))<=j+2 for j in range(1,cut+1))
assert (3*pow(70*l,l-1,131072)+2*pow(l,4,131072)-2)%131072==32
print(json.dumps({'ell':str(l),'base_parameter':a,'progression_modulus':L,'wheel_residue':w,'t':t,'cell':cs,'n_mod_M':nmod,'ell_mod_65536':l%65536,'n_mod_131072':32,'lucas':c,'shift':32,'divisor_lower_bound':36,'budget':34},sort_keys=True))
