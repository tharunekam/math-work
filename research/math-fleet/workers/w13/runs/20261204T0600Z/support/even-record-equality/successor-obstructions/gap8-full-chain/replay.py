from math import gcd, lcm, isqrt
from itertools import product
import json
W=360360; M=512*243*125*7*11*13; J=[1,2,3,4,5,6,8,9,10,12,16,18,20,24]; P=[2,3,5,7,11,13]
def tau(n):
    return sum(1+(d*d<n) for d in range(1,isqrt(n)+1) if n%d==0)
def vp(n,p):
    a=0
    while n%p==0: n//=p; a+=1
    return a
def divs(n):
    return [d for d in range(1,n+1) if n%d==0]
rows={}
for j in J:
    ps=[p for p in P if j%p==0]
    choices=[]
    for p in ps:
        if p==2: choices.append([vp(56-j,2)] if j in (8,16,24) else [vp(j,2)])
        elif vp(j,p)<vp(W,p): choices.append([vp(j,p)])
        else: choices.append(range(vp(j,p),j+2))
    ds=[]
    for es in product(*choices):
        d=1;t=1
        for p,e in zip(ps,es):d*=p**e;t*=e+1
        if 2*t<=j+2: ds.append(d)
    rows[str(j)]=sorted(ds)
counts={}; strict=0; passing=0
for n in range(0,M,W):
    if n%64!=56:continue
    ds=tuple(gcd(n-j,M) for j in J)
    if all(d in rows[str(j)] for j,d in zip(J,ds)):
        passing+=1;counts[ds]=counts.get(ds,0)+1
        if all(2*tau(d)<j+2 for j,d in zip(J,ds) if j>8):strict+=1
# square/cube residue witnesses for cofactor 16
assert all(x*x%5!=3 for x in range(5))
assert all(x**3%7!=5 for x in range(7))
# rows with budget allowing 3 divisors must have a nonsquare witness
witnesses={}
for j in J:
    for d in rows[str(j)]:
        if j==16:continue
        if (j+2)//tau(d)==3:
            witness=next(p for p in P if all((d*x*x+j)%p for x in range(p)))
            witnesses[f'{j}:{d}']=witness
assert passing==4400 and len(counts)==20 and strict==3312
p0=29;a0=220349;N=(pow(2,a0,M)*p0*p0+3*a0+1)%M
# multiplicative tau on divisors of M, independent of sqrt enumeration above
def wheel_tau(d):
    z=1
    for p in P:
        e=vp(d,p);z*=e+1;d//=p**e
    assert d==1;return z
K=2*wheel_tau(M)
fails=[j for j in range(1,K+1) if 2*wheel_tau(gcd(N-j,M))>j+2]
assert not fails and N%W==0 and N%64==56
assert all(M%lcm(p**(vp(M,p)-1)*(p-1),p**vp(M,p))==0 for p in P if p!=2)
# Explicit CRT witness for a and p0 (no gigantic exponent expansion).
a=a0+M*((5-a0)*pow(M,-1,p0*p0)%(p0*p0))
assert a%M==a0 and a%(p0*p0)==5
assert (pow(2,a,8*p0*p0)*p0*p0+3*a-15)%(8*p0*p0)==0
print(json.dumps(dict(W=W,M=M,rows=rows,witnesses=witnesses,profiles=len(counts),passing=passing,strict_profiles=sum(all(2*tau(d)<j+2 for j,d in zip(J,ds) if j>8) for ds in counts),strict_lifts=strict,N=N,paired_checks=K,failures=fails,seed_p=p0,seed_a=a),sort_keys=True,separators=(',',':')))
