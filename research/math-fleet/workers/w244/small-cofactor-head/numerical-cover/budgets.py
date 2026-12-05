"""Exact same-decade tail coefficients from the shared two-digit mantissa."""
from fractions import Fraction
from functools import cache
from math import isqrt
import sys

@cache
def product(n):
    return 1 if n == 0 else n % 10 * product(n // 10)

@cache
def mass(n):
    if n < 10:
        return 1 + n*(n-1)//2 if n else 0
    a, b = divmod(n,10)
    return 45*mass(a) + 1 + product(a)*b*(b-1)//2

def alpha(y):
    low=10
    coefficient=Fraction()
    for c in range(1,4):
        high=min(100,isqrt(10**c*y))
        if high>low:
            scale=10**(c+1)
            first=y*scale//high
            last=((y+1)*scale + low-1)//low
            coefficient+=Fraction(mass(last+1)-mass(first),45**2*9**c)
            low=high
    assert low==100
    return coefficient

def budgets(p,s,last):
    coefficients={y:alpha(y) for y in range(10,100)}
    for d in range(2,last+1):
        tail=sum((Fraction(5,9)**j for j in range(d,9)),Fraction())
        for y,coefficient in coefficients.items():
            t=9**(p+s)*(Fraction(3757,3000)-coefficient*tail)
            yield 10**d,y,t.numerator//t.denominator

if __name__=='__main__':
    p,s=map(int,sys.argv[1:3])
    last=int(sys.argv[3]) if len(sys.argv)>3 else 5
    for row in budgets(p,s,last):print(*row)
