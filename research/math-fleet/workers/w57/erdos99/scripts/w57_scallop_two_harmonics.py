from fractions import Fraction as F
from math import isqrt, factorial
import sys

# Machin's identity and alternating-series error bound.
def atan_partial(q, n):
    return sum((F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n)), F(0))

S = 10**12
p = F(3141592653589, S)
a5, a239 = atan_partial(5, 15), atan_partial(239, 15)
lo = 16*(a5-F(1,31*5**31))-4*a239
hi = 16*a5-4*(a239-F(1,31*239**31))
assert p < lo <= hi < p+F(1,S)
N = 512
# |theta'| < 9, |theta''| < 23, hence |g''| < 104 for either real component.
# The additional error bounds the phase rounding and Taylor remainders.
assert F(104,24*N*N)+F(1,10**8) < F(1,50000)
assert F(2**21,factorial(21)) < F(1,10**12)
assert F(2**22,factorial(22)) < F(1,10**12)
err = F(1,50000)

def coeff(k):
    re = im = F(0)
    for j in range(N):
        x = -F(1,2)+F(2*j+1,2*N)
        rad = F(4,3)*(1-x*x)
        root = isqrt(rad.numerator*S*S//rad.denominator)
        assert F(root,S)**2 <= rad < F(root+1,S)**2
        t = 2*k*p*(F(root,S)-1)
        assert 0 <= t < 2
        re += sum(((-1)**h*t**(2*h)/factorial(2*h) for h in range(11)),F(0))
        im -= sum(((-1)**h*t**(2*h+1)/factorial(2*h+1) for h in range(11)),F(0))
    return re/N, im/N

bounds = [(7579,7582,-5885,-5881),(1948,1953,-8230,-8225)]
for k,(rlo,rhi,ilo,ihi) in enumerate(bounds,1):
    re,im = coeff(k)
    assert F(rlo,10000) < re-err <= re+err < F(rhi,10000)
    assert F(ilo,10000) < im-err <= im+err < F(ihi,10000)
    print(f'k={k}: Re in ({rlo}/10000,{rhi}/10000), Im in ({ilo}/10000,{ihi}/10000)')
# Imaginary part of b*conj(a)^2: q*(r^2-s^2)-2*p*r*s.
rlo,rhi,sabs = F(7579,10000),F(7582,10000),F(5885,10000)
phi,qhi = F(1953,10000),-F(8225,10000)
upper = qhi*(rlo*rlo-sabs*sabs)+2*phi*rhi*sabs
assert rlo*rlo-sabs*sabs > 0
assert upper < -F(1,100)
assert rlo*rlo+F(5881,10000)**2 > F(9,10)**2
assert F(1948,10000)**2+F(8225,10000)**2 > F(4,5)**2
c=F(1,1000)
assert (1-c/F(9,10))*F(1,100) > 5*c/F(9,10)+c/F(4,5)
print('Im(b*conj(a)^2) <=',upper,'< -1/100')
print('two-harmonic lower bound: 1/1000; rational assertions passed')
print('Python',sys.version.split()[0])
