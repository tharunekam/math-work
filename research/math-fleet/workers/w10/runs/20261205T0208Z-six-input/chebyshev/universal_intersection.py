"""Targeted three-mark intersection: x=1, universal linear mark, integral-u Chebyshev mark."""
import json
from collections import Counter
from functools import cache
from math import gcd,isqrt
from sympy.ntheory.residue_ntheory import sqrt_mod
from exceptional_fibers import kernel,divisors_product

def run(amax,zmax):
    counts=Counter();hits=[]
    for a in range(1,amax+1):
        D=kernel(a+1); z0=isqrt((a+1)//D)
        for b in divisors_product(a,2*a+1):
            if b<=a: continue
            counts['coefficient_pairs']+=1
            m=a*b//gcd(a,b+1); mod=m//gcd(m,D)
            zmin=z0+1
            if a<=24: zmin=max(zmin,isqrt(30000//D)+1)
            # A modulus above zmax^2 and z>z0 forces 0<z²-z0²<mod, impossible.
            if mod>zmax*zmax-z0*z0: continue
            for r in sqrt_mod(z0*z0,mod,all_roots=True):
                zfirst=zmin+(int(r)-zmin)%mod
                for z in range(zfirst,zmax+1,mod):
                    u=D*z*z; c=(b+1)*u-1
                    X,rem=divmod(4*(b-a)*u*(u-1)-a,a*b)
                    Y,rem2=divmod(c-a-b,a*b)
                    assert rem2==0
                    if rem or X<=0 or Y<=0 or len({1,X,Y})!=3:continue
                    counts['positive_distinct_integer_candidates']+=1
                    W=(a+1)*(4*(b-a)*u*c-a*(b+1))
                    y=isqrt(W)
                    if y*y!=W:continue
                    marks=sorted([1,X,Y]);roots=[]
                    for q in marks:
                        F=(1+a*q)*(1+b*q)*(1+c*q)
                        y=isqrt(F);assert y*y==F
                        roots.append(y)
                    hits.append(dict(a=a,b=b,c=c,u=u,z=z,x=marks,roots=roots));counts['hits']+=1
    return dict(bounds=dict(a_max=amax,z_max=zmax,u='squarefree(a+1)*z^2 integral',
                            exclusion='a<=24 and u<=30000 previously exhausted'),
                counts=dict(counts),hits=hits)
if __name__=='__main__':print(json.dumps(run(300,50000),indent=2))
