"""For each generated trace-three seed, test the complete unknown trace-two gap."""
import numpy as np
from reduced_mask import terms
import unequal_trace as ex
from itertools import product

def mask(p):
    r,s=np.indices((p,p),dtype=np.int64)
    z=(r**3+s**3)%p; w=r*s%p
    # The leading coefficient vanishes at a possible specialization at infinity.
    allowed=(z+6*w-8)%p==0
    for x in {pow(a,3,p) for a in range(p)}:
        D=(1-x)%p;Z=(x+1)%p;K=(1-2*x)%p;H3=x*(x-2)**3%p
        f=(Z**3*w%p*w%p*w-3*Z*K*K%p*w%p*w+3*D*Z*Z*K%p*w+H3*z-D*K**3)%p
        allowed|=f==0
    return allowed

def triples(d,points):
    singles=[(q,ex.fromroots(*q,d)) for q in points]
    for L,P in singles:
        three=ex.plus(ex.plus(P,P),P)
        for R,S in singles:
            if L==R:continue
            other=ex.toroots(ex.plus(three,ex.neg(S)),d)
            if not other or min(other)<=0 or other in (R,L):continue
            if other in points and other<R:continue
            if len(set((*L,*R,*other)))!=6:continue
            for i in (0,1):
                r,s=sorted((R[i]/L[i],other[i]/L[i]))
                yield r,s,i,L,R,other

if __name__=='__main__':
    ex.mask=mask;ex.cases=triples;ex.main()
