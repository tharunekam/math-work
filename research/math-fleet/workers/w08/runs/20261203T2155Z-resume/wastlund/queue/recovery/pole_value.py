"""Exact extremal-path numerator identities, checked against equation (41)."""
from math import factorial, prod
from fractions import Fraction as Q
from trace_routh import disk_polynomial


def alpha(k,m,n,i,j):
    return Q(m*n*(i-j),k*(m-j)*(n-k+i))


def pole_value(k,m,n):
    return Q(factorial(k),k**k)*prod(
        1-alpha(k,m,n,i,j) for i in range(2,k) for j in range(1,i))


if __name__ == '__main__':
    count=0
    for k in range(1,10):
        for m in range(k,k+4):
            for n in range(k,k+5):
                p=disk_polynomial(k,m,n)
                assert sum(p)==pole_value(k,m,n)>0
                if m==n==k and k>=2:
                    inside=[alpha(k,k,k,i,j) for i in range(2,k) for j in range(1,i)]
                    slope=(k-1)**2+sum(a/(1-a) for a in inside)
                    assert -sum(i*v for i,v in enumerate(p))==sum(p)*slope
                count+=1
    print(f'{count} exact endpoint values checked; square log derivative confirmed at k=2..9.')
