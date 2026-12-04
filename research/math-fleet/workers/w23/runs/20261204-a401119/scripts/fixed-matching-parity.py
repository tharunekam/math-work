#!/usr/bin/env python3
"""Exact small-field witnesses and integer checks for the involutive-circle proof."""
import json
from math import gcd


def rem(a, f):
    while a.bit_length() >= f.bit_length():
        a ^= f << (a.bit_length()-f.bit_length())
    return a


def prod(a, b):
    v=0
    while b:
        if b&1: v ^= a
        a,b=a<<1,b>>1
    return v


def pgcd(a,b):
    while b:a,b=b,rem(a,b)
    return a


def power(a,n,mul):
    x=1
    while n:
        if n&1:x=mul(a,x)
        a,n=mul(a,a),n>>1
    return x


def prime_divisors(n):
    d=2
    while d*d<=n:
        if n%d==0:
            yield d
            while n%d==0:n//=d
        d+=1
    if n>1:yield n


def small_witness(m,poly,s):
    q=2**m; M=q+1
    mul=lambda x,y:rem(prod(x,y),poly)
    pw=lambda x,n:power(x,n,mul)
    assert poly.bit_length()==m+1 and pw(2,q)==2
    assert all(pgcd(pw(2,2**(m//p))^2,poly)==1 for p in prime_divisors(m))
    def tr(a):
        w=0
        for _ in range(m):
            w^=a;a=mul(a,a)
        assert w in [0,1]
        return w
    eta=next(a for a in range(q) if tr(a))
    def ext(x,y):
        a,b=x%q,x//q;c,e=y%q,y//q;be=mul(b,e)
        return (mul(a,c)^mul(eta,be))|((mul(a,e)^mul(b,c)^be)<<m)
    epw=lambda x,n:power(x,n,ext)
    inv=lambda a:pw(a,q-2)
    d=(((s-1)*pow(2,-1,M)%M)*(q-1)-1)%(q*q-1)
    assert d>0 and gcd(d,q*q-1)==1 and d%(q-1)==q-2 and (d+s)%M==0
    Q=range(q,2*q,2)
    P={u:epw(u,d)^epw(u^1,d) for u in Q}
    assert all(0<b<q for b in P.values())
    phi={u:ext(epw(u,d),inv(P[u]))&~1 for u in Q}
    assert set(phi.values())==set(Q) and all(phi[phi[u]]==u for u in Q)
    F=sum(u==v for u,v in phi.items())
    assert F==(gcd(s-1,M)+gcd(s+1,M)-2)//2
    fibers={}
    fixed_outputs=set()
    for u,v in phi.items():
        if u==v:
            b=P[u];assert tr(inv(b))==1 and b not in fixed_outputs
            fixed_outputs.add(b);fibers.setdefault(b,set()).update((u,u^1))
    for u,v in phi.items():
        if u>=v:continue
        p=P[u]
        assert p==P[v]
        for A,B in [(u,u^1),(v,v^1),(u,v),(u^1,v^1),(u,v^1),(u^1,v)]:
            k=A^B; assert 0<k<q
            a=ext(A,inv(k));b=ext(B,inv(k));assert a^b==1
            out=ext(k,epw(A,d)^epw(B,d))
            assert 0<out<q
            pts=fibers.setdefault(out,set())
            assert a not in pts and b not in pts
            pts.update((a,b))
    for out,points in fibers.items():
        if out==1:points.update((0,1))
        if tr(inv(out))==0:
            z=next(z for z in range(2,q) if mul(z,z)^z==inv(out))
            points.update((z,z^1))
    out,pts=next((v,sorted(points)[:6]) for v,points in sorted(fibers.items()) if len(points)>=6)
    assert len(set(pts))==6 and all(epw(x,d)^epw(x^1,d)==out for x in pts)
    return dict(m=m,base_modulus=poly,eta=eta,s=s,d=d,output=out,inputs=pts,
                fixed_classes=F,two_cycles=(q//2-F)//2)


def arithmetic(m,slopes):
    q=2**m;M=q+1;result=[]
    for s in sorted(set(slopes)):
        assert 0<s<M and gcd(s,M)==1
        val=s*s%M
        assert val in [1,M-1]
        A=gcd(s-1,M);B=gcd(s+1,M)
        F=(A+B-2)//2; cycles=(q//2-F)//2
        if s not in [1,M-1]:
            assert F+3*cycles>q//2
            if val==1:assert A*B==M and A>1 and B>1 and gcd(A,B)==1
            else: assert F==0
            result.append(dict(s=s,square=("1" if val==1 else "-1"),A=A,B=B,
                               fixed=F,two_cycles=cycles,needed_outputs=F+3*cycles,
                               available_outputs=q//2))
    return result


def crt(a,b,A,B):
    return (a+A*((b-a)*pow(A,-1,B)%B))%(A*B)


def main():
    arithmetic_rows=[];witnesses=[]
    for m,p in [(2,7),(3,11),(4,19),(5,37),(6,67),(7,131),(8,285),(9,None),(10,None),(12,None),(14,None),(16,None)]:
        M=2**m+1
        slopes=[s for s in range(1,M) if s*s%M in [1,M-1]]
        regs=arithmetic(m,slopes)
        arithmetic_rows.append(dict(m=m,nontrivial=regs))
        if p is not None:
            witnesses.extend(small_witness(m,p,row['s']) for row in regs)
    # A first composite Fermat-number example. Only four roots per sign,
    # never any allocation or census in GF(2^64).
    A,B=641,6700417; M=2**32+1
    assert A*B==M and all(list(prime_divisors(p))==[p] for p in (A,B))
    root=2**16
    assert root**2%M==M-1
    residues=[crt(ia*t,ib*t,A,B) for t in (1,root) for ia in [-1,1] for ib in [-1,1]]
    assert len(set(residues))==8
    arithmetic_rows.append(dict(m=32,nontrivial=arithmetic(32,residues)))
    # GF(4) has only one unit orbit modulo 3: {1,2}; every derivative
    # on those two permutation powers is constant at normalized increment one.
    assert {pow(2,i,3) for i in range(2)}=={1,2}
    print(json.dumps(dict(scope="Finite integer replay and small explicit field witnesses; no Lean receipt and no census at degree 64.",arithmetic=arithmetic_rows,small_full_witnesses=witnesses),indent=2))


if __name__=="__main__":main()
