"""Exact coefficient computation for 9*T(n(z)) integral and a=2 or 4."""
from functools import lru_cache
from math import isqrt
import random
from multiscale import polynomial


def signal(coeff):
    return (coeff>0)-(coeff<0)


@lru_cache(maxsize=500000)
def local_q(r,c,lower_sign):
    # 9 times the high prefix has remainder r and is 0 mod every fixed power of 10.
    # Its integer part therefore ends in digits ...rrr. At the boundary add c/9.
    j,t=divmod(r+c,9)
    if t==0 and lower_sign<0:j,t=j-1,9
    h=len(str(abs(j)))+3
    B=10**h
    dig=f'{(r*((B-1)//9)+j)%B:0{h}d}'
    value=0
    previous=ord(dig[0])-48
    for ch in dig[1:]:
        delta=ord(ch)-48
        value=10*value+abs(previous-delta)
        previous=delta
    return 10*value+abs(previous-t)


def coefficients(a,b,d,e):
    return [e*(e+3)//2,d*(2*e+3)//2,b*(2*e+3)//2+d*d//2,b*d,
            a*(2*e+3)//2+b*b//2,a*d,a*b,0,a*a//2]


def qi(C,i):
    s=next((signal(x) for x in reversed(C[:i]) if x),0)
    return local_q(sum(C[i+1:])%9,C[i],s)


def verify():
    random.seed(1021)
    for _ in range(3200):
        a=random.choice((2,4))
        b,d=(2*random.randrange(-1000,1001) for _ in range(2))
        e=3*random.randrange(-1000,1000)-(a+b+d)%3
        p,w=polynomial(a,b,d,e)
        C=coefficients(a,b,d,e)
        if len(p)<7:p += [0]*(7-len(p))
        for i in range(1,7):
            assert 10*qi(C,i)==p[i],(a,b,d,e,i,qi(C,i),p[i])


if __name__=='__main__':
    verify()
    print('3200 exact formula comparisons passed')
