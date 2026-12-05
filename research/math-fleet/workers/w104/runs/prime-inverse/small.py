"""Enumerate the primitive torus pairs and directly replay one full projective orbit."""
from math import gcd,isqrt

def factors(n):
    a=[]
    for i in range(2,isqrt(n)+1):
        if n%i:continue
        a.append(i)
        while n%i==0:n//=i
    if n>1:a.append(n)
    return a

def census(p,poly,index=3):
    q=2**p;M=q+1;K=M//index
    def mul(x,y):
        w=0
        while y:
            if y&1:w^=x
            y>>=1;x<<=1
            if x&q:x^=poly
        return w
    def emul(x,y):
        a,b=x%q,x//q;c,d=y%q,y//q;t=mul(b,d)
        return (mul(a,c)^t)|((mul(a,d)^mul(b,c)^t)*q)
    def epow(x,e):
        z=1
        while e:
            if e&1:z=emul(z,x)
            x=emul(x,x);e>>=1
        return z
    def inv(x):
        assert x
        return epow(x,q*q-2)
    # Rabin's irreducibility test; p is prime, and neither zero nor one is a root.
    assert poly.bit_count()%2==1 and poly&1 and epow(2,q)==2
    for a in range(2,q):
        z=epow(a+q,q-1)
        if all(epow(z,M//r)!=1 for r in factors(M)):break
    else:raise AssertionError('no generator')
    z=epow(z,index);h=z//q
    prev,cur=0,h
    hs={}
    for i in range(1,(K+1)//2):
        if gcd(i,K)==1:
            assert cur not in hs
            hs[cur]=i
        prev,cur=cur,mul(h,cur)^prev
    slopes={}
    for t,i in hs.items():
        ti=inv(t)
        if ti not in hs:continue
        j=hs[ti]
        for e in (j,-j):
            r=e*pow(i,-1,K)%K
            if index==3:r+=K*((1-r)*pow(K,-1,3)%3)
            elif r%3!=1:r=(-r)%M
            slopes[r]=i
    H=0
    while (8*(H+1))**3<=q:H+=1
    low={((a*pow(b,-1,M))*sign)%M for a in range(1,H+1) for b in range(1,H+1)
         if gcd(a,b)==1 and gcd(b,M)==1 for sign in (1,-1)}
    eligible={r for r in slopes if r not in low and r*r%M!=1}
    assert {pow(r,-1,M) for r in eligible}==eligible
    if eligible:
        r=min(eligible);i=slopes[r]
        d=(q-2)+(q-1)*((r-(q-2))*pow(q-1,-1,M)%M)
        u=epow(z,i);x=inv(1^u)
        points={0,1,q,q^1}
        z0=x
        for _ in range(2*p):
            for w in (z0,inv(z0),inv(z0^1)):
                points.update((w,w^1))
            z0=emul(z0,z0)
        assert len(points)==6*p+4
        assert all(epow(w,d)^epow(1^w,d)==1 for w in points)
        witness=(r,d,x,len(points))
    else:witness=None
    print(f'p={p} modulus={poly} generator_order={K} slopes={len(slopes)} high_nonfixed_reciprocal_pairs={len(eligible)//2} witness={witness}',flush=True)
if __name__=='__main__':
    for p,poly in [(5,37),(7,131),(11,2053),(13,8219)]:census(p,poly)
    for p,poly in [(5,37),(7,131)]:census(p,poly,1)
