"""Simultaneous local comparison of two homogeneous maps, including cancellation."""
from fractions import Fraction as F
from functools import cache
from math import gcd,comb
from pathlib import Path
import sys
import sympy as s

from k4_bound import hm,halves

def val(a,p):
    if not a:return 10**30
    i=0
    while a%p==0:
        a//=p;i+=1
    return i

def class_chart(poly,j,p):
    # Coefficients of f(j+p*t)
    return [p**i*sum(poly[a]*comb(a,i)*j**(a-i) for a in range(i,len(poly)))
            for i in range(len(poly))]

def padic(nums,rs,p):
    # Exact maximum of g_num/g_r (p-adic exponents). Coefficient contents are
    # extracted before splitting disks. A common zero over Z_p is impossible.
    def visit(Fs,Rs):
        fg=min(val(a,p) for f in Fs for a in f)
        rg=min(val(a,p) for f in Rs for a in f)
        Fs=[[c//p**fg for c in f] for f in Fs]
        Rs=[[c//p**rg for c in f] for f in Rs]
        out=[]
        for j in range(p):
            bads=all(hm.modvals(f,j,p)==0 for f in Fs)
            badr=all(hm.modvals(f,j,p)==0 for f in Rs)
            if not bads and not badr:out.append(0);continue
            g=[class_chart(f,j,p) for f in Fs] if bads else [[1]]
            h=[class_chart(f,j,p) for f in Rs] if badr else [[1]]
            out.append(visit(g,h))
        return fg-rg+max(out)
    return max(visit(nums,rs),
               visit([class_chart(f[::-1],0,p) for f in nums],
                     [class_chart(f[::-1],0,p) for f in rs]))

def prime_set(forms):
    A,B=forms
    P,Q=(s.Poly.from_list(list(reversed(f)),gens=hm.x) for f in forms)
    S=int(s.resultant(P,Q,hm.x))
    return set(s.factorint(abs(S)))|set(s.factorint(gcd(abs(A[-1]),abs(B[-1]))))

def arch(nums,rs):
    def visit(Fs,Rs,depth):
        lower=max(hm.spread(f) for f in Fs)
        upper=max(abs(t) for f in Rs for t in f)
        if lower and depth>=5:return upper/lower
        if depth>25:raise ValueError('undecided interval')
        Ls,Us=zip(*(halves(f) for f in Fs))
        Lr,Ur=zip(*(halves(f) for f in Rs))
        return max(visit(Ls,Lr,depth+1),visit(Us,Ur,depth+1))
    def bc(fs):return [hm.bernstein(f,F(-1),F(1)) for f in fs]
    return max(visit(bc(nums),bc(rs),0),
               visit(bc([f[::-1] for f in nums]),bc([f[::-1] for f in rs]),0))

@cache
def maps(k,n):
    r=hm.primitive_forms(-hm.low(-k)/hm.low(k))
    v=hm.primitive_forms(hm.low(n)/hm.low(k))
    return r,v

def height_cap(k,n):
    r,v=maps(k,n)
    gap=len(v[0])-len(r[0])
    assert gap>0
    # Only primes in the numerator of g_v/g_r can increase the bound.
    primes=sorted(p for p in prime_set(v) if p>1)
    ratios=[padic(v,r,p) for p in primes]
    finite=F(1)
    for p,e in zip(primes,ratios):finite*=F(p)**e
    real=arch(v,r)
    H=s.integer_nthroot(int(finite*real),gap)[0]
    print("k,n",k,n,"gap",gap,"primes",primes,"v_p maxima",ratios,"real factor ≤",float(real),"H cap",H,flush=True)
    return int(H)

def verify(k,nondiv):
    caps={n:height_cap(k,n) for n in nondiv}
    H=max(caps.values())
    M=int(s.integer_nthroot(2*k*k+4,2)[0])
    r,_=maps(k,nondiv[0])
    vv={j:maps(k,j)[1] for j in range(-M,M+1) if j and abs(j)!=k}
    count=one=two=0
    for b in range(1,H+1):
        for a in range(-H,H+1):
            if a in (0,b,-b) or gcd(a,b)!=1:continue
            h=max(abs(a),b)
            r0=hm.evaluate(r,a,b)
            if r0 is None or r0<=1:continue
            count+=1
            good=[]
            for j,f in vv.items():
                if j in caps and h>caps[j]:continue
                v=hm.evaluate(f,a,b)
                if v is None or v<=1 or v.numerator>r0.numerator:continue
                D=v**3+r0**3-1
                assert s.integer_nthroot(D.numerator,3)[1] and s.integer_nthroot(D.denominator,3)[1]
                good.append((j,v))
            if len(good)>=2:
                two+=1
                print("viable pivot",k,F(a,b),r0,good,flush=True)
            elif good:one+=1
    print("k",k,"total candidates with two neighbors",two,"with one",one,"positive pivots inside height cap",count,flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('k',type=int)
    args=parser.parse_args()
    k=args.k
    M=int(s.integer_nthroot(2*k*k+4,2)[0])
    verify(k,[n for m in range(2,M+1) if k%m for n in (m,-m)])
