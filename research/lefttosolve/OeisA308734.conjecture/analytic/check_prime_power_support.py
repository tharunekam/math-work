from fractions import Fraction as F
from math import gcd,isqrt

def trunc_v(a,p,e):
    v=0
    while v<e and a%p==0:
        a//=p
        v+=1
    return v

def local(p,e,a):
    if e==0 or p%4==1: return F(1)
    v=trunc_v(a,p,e)
    if v<e: return F(p+1,p) if v%2==0 else F(0)
    return F(1) if e%2==0 else F(1,p)

# Every child average equals its parent's weight (including e=0).
mc=0
for p in (3,5,7,11,13,19):
    for e in range(5):
        if p**(e+1)>300000: break
        for a in range(p**e):
            assert sum(local(p,e+1,a+j*p**e) for j in range(p))/p==local(p,e,a)
            mc+=1
print('prime-power conditional-mean identities:',mc)

# Exact transformed progression versus independent direct sum-of-squares table.
lim=24000
norm=bytearray(lim+1)
for x in range(isqrt(lim)+1):
    for y in range(isqrt(lim-x*x)+1): norm[x*x+y*y]=1
extract=0; zeros=0; unit=0
for factors in (((3,2),(5,2)),((3,3),(7,2)),((3,4),(5,1)),((7,3),(13,1)),((5,3),(11,2)),((3,2),(7,1),(11,1))):
    P=1
    for p,e in factors: P*=p**e
    for lam in (1,2):
        W=8*P; mod=W//lam
        for m in range(1,lim+1):
            if m%8 not in ((1,5) if lam==1 else (2,)): continue
            a=(m//lam)%mod
            g=G=1; forbidden=False; local_weight=F(1)
            for p,e in factors:
                v=trunc_v(a,p,e); g*=p**v
                local_weight*=local(p,e,a)
                if p%4==3 and v<e and v%2: forbidden=True
                G*=p**(v+(p%4==3 and v==e and v%2==1))
            if forbidden:
                assert local_weight==0 and not norm[m]
                zeros+=1
                continue
            k=mod//g
            assert gcd(G//g,k)==1
            beta=(a//g)*pow(G//g,-1,k)%k
            assert gcd(beta,k)==1 and beta%4==1
            pred=m% (lam*G)==0 and (m//(lam*G))%k==beta
            assert bool(norm[m])==(pred and bool(norm[m//(lam*G)]))
            calc=F(W,lam*G*k)
            for p,e in factors:
                if p%4==3 and k%p==0: calc*=F(p+1,p)
            assert calc==local_weight
            extract+=1
            if m% (lam*G)==0: unit+=1
print('prime-power extraction/normalization checks:',extract)
print('forced odd-valuation zero checks:',zeros)
print('extracted integral residual checks:',unit)

# Omitted-prime update on physical offsets with arbitrary rational cell weights.
for q in (7,11,19,23,31):
    offsets=[u*9**b+v*25**d for u,v in ((1,1),(4,1),(1,4)) for b in range(1,5) for d in range(1,5)]
    weights=[F((i%9)+1,(i%5)+1) for i in range(len(offsets))]
    base=sum(weights)
    values=[sum(w*local(q,1,a-s) for s,w in zip(offsets,weights)) for a in range(q)]
    assert values[0]==F(q+1,q)*base
    assert sum(values)==q*base
    assert min(values[1:])<=base*(1-F(1,q*(q-1)))
print('omitted-prime weighted update checks: 5')
