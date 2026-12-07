"""Compare negative surplus Mellin residues from the two original queue orientations."""

from fractions import Fraction as Q
from functools import cache
from math import factorial, prod


def beta(g,k):
    return factorial(k-1)/prod(g+i for i in range(k))


def physical_residue(k,n,A):
    t=-1-A
    @cache
    def res(i,q):
        horizon=k+t-i
        den=horizon+(1+A*Q(n,n-k+i))*q
        if not den:
            assert i==k and q==1
            return -A
        new=res(i+1,q+1) if i<k else 0
        dead=res(i,q-1) if q else 0
        return (horizon*new+q*dead)/den
    return res(1,1)


def transposed(k,n,A,t,skipfirst):
    @cache
    def rec(i,q):
        horizon=n-i
        nxt=rec(i+1,q+1) if i<k else 1
        if q==0:
            return nxt if horizon else Q(1)
        dead=rec(i,q-1)
        rate=horizon+q
        tilt=0 if skipfirst and i==q==1 else A*n*q/(i+t)
        return (horizon*nxt+q*dead)/(rate+tilt)
    return rec(1,1)


def main():
    count=0
    for k in range(2,13):
        for n in (k,k+1,2*k,11*k):
            for A in (Q(1,9),Q(1,2),Q(4,5)):
                t=-1-A
                direct=physical_residue(k,n,A)
                trans=-A*transposed(k,n,A,t,True)
                assert direct==trans<0
                F0=transposed(k,n,A,Q(0),False)
                slope=-beta(t,k)*direct/F0
                assert slope>0
                count+=1
    print(f'{count} exact two-orientation negative surplus residues and strict cutoff slopes')


if __name__=='__main__':
    main()
