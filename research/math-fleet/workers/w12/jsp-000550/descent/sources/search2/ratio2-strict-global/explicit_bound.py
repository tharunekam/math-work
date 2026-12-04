"""Directed interval proof of the strict-character explicit-formula bound."""
from collections import Counter
from fractions import Fraction as F
from math import factorial,isqrt
import json
from frobenius import HERE,setup,records
from intervals import I,SCALE,PI,L,kernel


def constants():
    # Exact Machin bounds from alternating arctangent series.
    a5=sum(((-1)**j*F(1,5)**(2*j+1)/(2*j+1) for j in range(25)),F())
    a239=sum(((-1)**j*F(1,239)**(2*j+1)/(2*j+1) for j in range(25)),F())
    assert F(PI.lo,SCALE)<16*(a5-F(1,5)**51/51)-4*a239 and 16*a5-4*(a239-F(1,239)**51/51)<F(PI.hi,SCALE)
    gamma_lower=F(57721,100000)
    harmonic=sum(SCALE//j for j in range(1,100001))
    assert (harmonic-I(100001).monotone('ln').hi)*gamma_lower.denominator>gamma_lower.numerator*SCALE
    assert F(22,7)**40/factorial(40)<F(1,SCALE) and F(22,7)**41/factorial(41)<F(1,SCALE)
    return I(gamma_lower)


def arch_upper():
    step=I(F(1,1024)); count=23*512
    # 1-F(x) <= pi^2*x^2/(2*L^2). At zero use 1/(2sinh(x/2))<=1/x.
    initial=PI*PI/(2*L*L)*(45*step*step/2+9*step*step*step/6)
    upper=initial.hi; previous=step
    for j in range(2,count+1):
        right=step*j
        h=(-previous/2).monotone('exp');h2=h*h
        weight=45*h/(1-h2)+9*h/(1+h2)
        # (1-F) is increasing on [0,L], and both archimedean weights decrease.
        upper+=(step*(1-kernel(right))*weight).hi
        previous=right
    assert previous.lo==L.lo and previous.hi==L.hi
    h=(-L/2).monotone('exp')
    # Integral of exp(-x/2)/(1-exp(-x)) from L onward is at most this bound.
    upper+=(2*54*h/(1-h*h)).hi
    return I(0,upper)


def main():
    gamma=constants();generic,specific,profile=setup();rows=records('prime_data.jsonl')
    endpoint=200000; sieve=bytearray(b'\x01')*(endpoint+1);sieve[0:2]=b'\x00\x00'
    for i in range(2,isqrt(endpoint)+1):
        if sieve[i]:sieve[i*i::i]=bytes(len(sieve[i*i::i]))
    assert sorted(z[0] for z in rows)==[i for i in range(endpoint+1) if sieve[i]]
    assert I(endpoint).monotone('ln').lo>L.hi
    lower=0; summed_primes=0
    for row in rows:
        p=row[0]; lp=I(p).monotone('ln')
        if lp.lo>=L.hi:continue
        if len(row)==3:
            assert p in (2,3,5,509)
            ct=Counter(row[1]);fs=sorted(ct);sig=[tuple(ct[f] for f in fs)]
        else:
            fs,sig=specific.get(p,generic[tuple(row[1])]);ct={f:max(z[j] for z in sig) for j,f in enumerate(fs)}
        even=I(0);weights=[]
        for f in fs:
            odd=I(0);fq=lp*f;m=1
            while (fq*m).lo<L.hi:
                height=fq*m;assert height.hi<L.lo
                weight=2*fq*(-height/2).monotone('exp')*kernel(height)
                if m%2:odd+=weight
                else:even+=ct[f]*weight
                m+=1
            weights.append(odd)
        lower+=even.lo+min(sum(n*(w.lo if n>=0 else w.hi) for n,w in zip(z,weights,strict=True)) for z in sig)
        summed_primes+=1
    disc=2**64*5**50*509**18
    arch=arch_upper();rhs=I(disc).monotone('ln')-45*gamma-45*(8*PI).monotone('ln')-9*PI/2+arch
    assert lower>rhs.hi
    report=profile|{'rational_primes_in_support':summed_primes,'L':'23/2','lower_bound_prime_sum':I(lower,lower).bounds()[0],'upper_bound_geometric_side':rhs.bounds()[1],'upper_bound_archimedean_integrals':arch.bounds()[1],'certified_margin':I(lower-rhs.hi,lower-rhs.hi).bounds()[0],'strict_dimension_under_quadratic_character_GRH':0}
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
