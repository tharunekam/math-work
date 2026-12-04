"""Exact finite parameter generator for a signed quartic output and its pure-square group."""
from functools import lru_cache
from math import gcd,isqrt


@lru_cache(maxsize=512)
def root_classes(mod):
    result=[[] for _ in range(mod)]
    for a in range(mod):result[a*a%mod].append(a)
    return result


@lru_cache(maxsize=2048)
def possible_offsets(W_modulus,b4):
    # 2(b4/g) always divides the quadratic's coefficient and modulus.
    return [r for r in range(2*b4) if
            (W_modulus-r*r-b4)%(2*(b4//gcd(r,b4)))==0]


def candidate_interiors(W,b4):
    if W<=0:return
    cmax=isqrt(W//7)
    mod0=2*b4
    for cmod in possible_offsets(W%mod0,b4):
        for c in range(cmod or mod0,cmax+1,mod0):
            g=gcd(c,b4)
            step=b4//g
            low=max(2*c*b4,(b4*(W-c*c)+3*c-1)//(3*c))
            high=min((W-3*c*c)*b4//(2*c),(W-c*c-b4)*b4//(2*c))
            if high<low:continue
            zlo=isqrt(low-1)//step+1
            zhi=isqrt(high)//step
            if zlo>zhi:continue
            d=2*(c//g)*step
            rhs=W-c*c-b4
            k=gcd(d,mod0)
            if rhs%k:continue
            mod=mod0//k
            target=(rhs//k)*pow(d//k,-1,mod)%mod if mod>1 else 0
            for r in root_classes(mod)[target]:
                for z in range(zlo+(r-zlo)%mod,zhi+1,mod):
                    b3=step*z;b1=(c//g)*z
                    y0,rem=divmod(W-2*b1*b3-c*c,b4)
                    assert not rem and y0>0 and y0%2
                    assert b1*b1>=y0*c and y0*b3>=2*b1*c and b3*b3>=2*c*b4
                    yield (c,b3,b1,(y0-1)//2)
