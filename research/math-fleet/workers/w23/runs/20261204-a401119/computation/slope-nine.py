#!/usr/bin/env python3
"""Finite-field verification of degree 2m slope-nine exceptions to the large-r bound."""
import json, math

def pp(a,b):
    c=0
    while b:
        if b&1:c^=a
        a<<=1;b>>=1
    return c

def rem(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a

def gcdp(a,b):
    while b:a,b=b,rem(a,b)
    return a

def power(a,k,mul):
    u=1
    while k:
        if k&1:u=mul(a,u)
        a=mul(a,a);k>>=1
    return u

def primes(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%i for i in range(2,math.isqrt(p)+1))]

def base(e):
    for f in range(2**e+1,2**(e+1),2):
        mul=lambda a,b:rem(pp(a,b),f)
        if power(2,2**e,mul)==2 and all(gcdp(power(2,2**(e//p),mul)^2,f)==1 for p in primes(e)):
            return f,mul
    raise AssertionError

def tower(e,mul,eta):
    mask=(1<<e)-1
    def m(x,y):
        a,b,c,d=x&mask,x>>e,y&mask,y>>e
        h=mul(b,d)
        return mul(a,c)^mul(h,eta)^((mul(a,d)^mul(b,c)^h)<<e)
    return m

def tr(a,e,mul):
    x=0
    for _ in range(e):x^=a;a=mul(a,a)
    assert x in (0,1)
    return x

def AS(x,e,mul):
    # Binary row reduction of h -> h^2+h, including original linear combination.
    B={}
    for i in range(e):
        u=1<<i;v=mul(u,u)^u
        while v:
            j=v.bit_length()-1
            if j not in B:B[j]=(v,u);break
            w,z=B[j];v^=w;u^=z
    assert len(B)==e-1
    out=0;v=x
    while v:
        j=v.bit_length()-1
        if j not in B:return None
        w,z=B[j];v^=w;out^=z
    assert mul(out,out)^out==x
    return out

def ex(e):
    m=2*e;r=2**e;q=r*r;d=4*q-5
    assert math.gcd(d,q*q-1)==1 and (d+9)%(q+1)==(d+1)%(q-1)==0
    f,F=base(e);iv=lambda a:power(a,r-2,F)
    eta=next(x for x in range(1,r) if tr(x,e,F)==1)
    K=tower(e,F,eta);inv=lambda x:power(x,q-2,K)
    qual=None
    for t in range(2,r):
        rhs=power(t,3,F)^t^1
        ya=AS(rhs,e,F)
        if ya is None:continue
        for y in (ya,ya^1):
            if not y:continue
            A=F(y,iv(F(t^1,t^1)));B=F(F(t,t^1),iv(y))
            if tr(A,e,F)*tr(B,e,F)!=1:continue
            c=F(t^1,iv(t));v=F(y,iv(F(t,t)))
            h=K(c,AS(F(v,iv(F(c,c))),m,K))
            assert h>=r and K(h,h)^K(c,h)==v and power(h,r,K)==h^c
            assert tr(inv(h),m,K)==1
            P=power(h,5,K)^power(h,4,K)^power(h,3,K)^h
            assert 0<P<r
            qual=(t,y,c,v,h,P);break
        if qual:break
    if qual:
        t,y,c,v,h,P=qual; hs=[h,h^c];b=K(P,P)
        eta2=inv(K(h,h));assert tr(eta2,m,K)==1
        L=tower(m,K,eta2)
        x=q; xp=power(x,r,L);z=AS(inv(b),m,K)
        assert z is not None and z not in (0,1)
        xs=[x,x^1,xp,xp^1,z,z^1]
        cert=dict(t=t,y=y,c=c,v=v,h=hs,sqrt_output=P)
    else:
        # Tiny uncaptured cases: search actual complete pairs until a six-point fiber.
        assert e<=4,e
        eta2=next(x for x in range(1,q) if tr(x,m,K)==1)
        L=tower(m,K,eta2);D={};xs=None
        for x in range(0,q*q,2):
            b=power(x,d,L)^power(x^1,d,L)
            row=D.setdefault(b,[]);row.extend([x,x^1])
            if len(row)==6:xs=row;break
        assert xs is not None
        cert=dict(method='direct three-pair witness')
    assert len(set(xs))==6
    vals=[power(x,d,L)^power(x^1,d,L) for x in xs]
    assert vals==[b]*6
    return dict(e=e,m=m,d=d,base_modulus=f,tower_constants=[eta,eta2],output=b,
                six_distinct_inputs=xs,full_derivatives=vals,elliptic_witness=cert)

if __name__=='__main__':
    print(json.dumps([ex(e) for e in range(2,11)],indent=2))
