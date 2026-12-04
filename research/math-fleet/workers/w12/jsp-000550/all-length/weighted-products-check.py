#!/usr/bin/env python3
"""Exact regression controls for the weighted-product exponent theorem."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod
from random import Random
import json


def moments(w):
    k = len(w)
    s = sum(w)
    return next((j for j in range(1,k) if sum((k*a-s)*(2*i-k+1)**j for i,a in enumerate(w))), None)


def order_division(w):
    # Coefficients in ascending order. Multiplicity of X=1 is the order of
    # the centered moment sequence, by the triangular falling-factorial basis.
    k = len(w)
    f = [k*a-sum(w) for a in w]
    if not any(f):
        return None
    j=0
    while sum(f)==0:
        q=[]
        for a in f[:-1]:
            q.append((q[-1] if q else 0)-a)
        assert f[-1]==q[-1]
        f=q
        j+=1
    return j


def direct():
    hist=Counter(); best=Fraction(0); winners=[]
    for w in product(range(3),repeat=7):
        if min(w)!=0 or max(w)==0: continue
        j=moments(w)
        K=sum(max(a-b,0) for a in w for b in w)
        e=Fraction(7*j,K)
        hist[str(e)]+=1
        if e>best:best=e;winners=[]
        if e==best:winners.append(w)
    return best, sorted(winners), hist


def threshold():
    hist=Counter();best=Fraction(0);winners=[]
    for A in range(1,127):
        B=A
        while True:
            w=tuple(((A>>i)&1)+((B>>i)&1) for i in range(7))
            # Layer-cake distance, independent of pairwise difference sum.
            a,b=A.bit_count(),B.bit_count()
            K=a*(7-a)+b*(7-b)
            j=order_division(w)
            e=Fraction(7*j,K)
            hist[str(e)]+=1
            if e>best:best=e;winners=[]
            if e==best:winners.append(w)
            if B==0:break
            B=(B-1)&A
    return best,sorted(winners),hist


def cross(w,v):
    k=len(w)
    assert k==len(v) and sum(w)==sum(v)
    return Fraction(sum(max(a-b,0) for a in w for b in v),k)


def layer_cross(w,v):
    k=len(w); lo=min(w+v);hi=max(w+v)
    return Fraction(sum(sum(a>t for a in w)*sum(b<=t for b in v) for t in range(lo,hi)),k)


def rational_equality_pattern(w,v,j,D):
    k=len(w); mu=sum(w)//k
    a=tuple(t-mu for t in w);b=tuple(t-mu for t in v)
    if not any(a) or not any(b): return
    vals=set(a);assert vals==set(b) and len(vals)==2 and min(vals)<0<max(vals)
    p,q=max(vals),-min(vals)
    assert (p,q) in ((1,1),(1,2),(2,1))
    base=p+q; h=k
    while h%base==0:h//=base
    assert h==1
    assert D==j==Fraction(p*q*k,p+q)


def prime_powers(n):
    d=2
    while d*d<=n:
        if n%d==0:
            q=1
            while n%d==0:n//=d;q*=d
            yield q
        d+=1
    if n>1:yield n


def packet_matrix(A,B):
    k=len(A); L=lcm(*A);assert L==lcm(*B)
    W=[[1]*k for _ in range(k)]
    # Factor each interval term, not the potentially enormous LCM.
    powers={}
    for x in A:
        for q in prime_powers(x):
            p=next((d for d in range(2,int(q**0.5)+1) if q%d==0),q)
            powers[p]=max(powers.get(p,1),q)
    assert prod(powers.values())==L
    for q in powers.values():
        if q<=k:continue
        i=[i for i,a in enumerate(A) if a%q==0]
        j=[j for j,b in enumerate(B) if b%q==0]
        assert len(i)==len(j)==1
        W[i[0]][j[0]]*=q
    return W


def main():
    d=direct();t=threshold();assert d==t
    assert d[0]==Fraction(14,5)
    assert d[1]==[(0,1,0,0,0,1,0),(1,0,1,1,1,0,1)]
    assert sum(d[2].values())==2058
    rng=Random(550677)
    cross_controls=0;rational_controls=0;critical_controls=0
    for k in range(2,15):
        for _ in range(1500):
            w=tuple(rng.randrange(-3,4) for _ in range(k))
            # force integer mean on alternating trials
            if _%2==0:w=w[:-1]+(w[-1]-sum(w)%k,)
            v=list(w);rng.shuffle(v)
            for _ in range(3):
                i,j=rng.sample(range(k),2);a=rng.randrange(-2,3);v[i]+=a;v[j]-=a
            v=tuple(v)
            D=cross(w,v);assert D==layer_cross(w,v)
            Dw=cross(w,w);Dv=cross(v,v)
            assert 2*D>=Dw+Dv
            jw,jv=moments(w),moments(v)
            assert jw==order_division(w) and jv==order_division(v)
            js=[j for j in (jw,jv) if j is not None]
            if js and sum(w)%k==0:
                j=min(js);mu=sum(w)//k
                Hw=sum(abs(a-mu) for a in w)//2
                Hv=sum(abs(a-mu) for a in v)//2
                assert D>=max(Hw,Hv)>=j
                if D==j:
                    rational_equality_pattern(w,v,j,D);critical_controls+=1
                rational_controls+=1
            cross_controls+=1
    # Nonrandom critical-pattern controls: uniform versus a second difference,
    # the length-four ideal partition, and the length-three 1,-2,1 rule.
    for w,v in [((1,-2,1),(0,0,0)),((1,-1,-1,1),(1,-1,-1,1)),((1,-2,1),(1,-2,1))]:
        j=min(x for x in (moments(w),moments(v)) if x is not None)
        D=cross(w,v);assert D==j;rational_equality_pattern(w,v,j,D)
        critical_controls+=1
    # Actual equal-LCM controls, including overlapping blocks; no disjoint
    # exclusion is inferred from the finite range.
    repeats=0;packet_controls=0
    for k in range(2,13):
        blocks=defaultdict(list)
        for n in range(160):
            A=tuple(range(n+1,n+k+1));blocks[lcm(*A)].append(A)
        for li in blocks.values():
            for z,A in enumerate(li):
                for B in li[z+1:]:
                    repeats+=1;W=packet_matrix(A,B);lam=lcm(*range(1,k+1))
                    for _ in range(8):
                        w=tuple(rng.randrange(-2,3) for _ in A)
                        v=list(w);rng.shuffle(v);i,j=rng.sample(range(k),2);v[i]+=1;v[j]-=1;v=tuple(v)
                        R=prod((Fraction(b)**e for b,e in zip(B,v)),start=Fraction(1))/prod((Fraction(a)**e for a,e in zip(A,w)),start=Fraction(1))
                        Q=prod(W[i][j]**max(w[i]-v[j],0) for i in range(k) for j in range(k))
                        C=sum(map(abs,w))+sum(map(abs,v));bound=lam**C
                        assert (Q*bound)%R.denominator==0 and (R.denominator*bound)%Q==0
                        packet_controls+=1
    print(json.dumps({'seven_weight_vectors':sum(d[2].values()),'best_exponent':str(d[0]),'maximizers':d[1],'histogram':dict(sorted(d[2].items())),'range_ge_3_upper':'7/3','cross_energy_and_moment_controls':cross_controls,'rational_target_controls':rational_controls,'critical_pattern_controls':critical_controls,'actual_equal_lcm_pairs':repeats,'exact_packet_denominator_controls':packet_controls},indent=2,sort_keys=True))

if __name__=='__main__':main()
