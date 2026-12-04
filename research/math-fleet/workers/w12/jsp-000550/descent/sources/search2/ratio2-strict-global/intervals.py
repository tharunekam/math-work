"""Rational endpoints with scale 10**24. Decimal ln/exp are correctly rounded."""
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction

SCALE = 10**24


def ceildiv(x, y):
    return -((-x)//y)


class I:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        if hi is not None:
            assert lo <= hi
            self.lo, self.hi = lo, hi
        else:
            q = Fraction(lo) * SCALE
            self.lo, self.hi = q.numerator//q.denominator, ceildiv(q.numerator,q.denominator)

    def __add__(self, other):
        b = interval(other)
        return I(self.lo+b.lo, self.hi+b.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self+(-interval(other))

    def __rsub__(self, other):
        return interval(other)+(-self)

    def __mul__(self, other):
        b = interval(other)
        products = (self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(products)//SCALE, ceildiv(max(products),SCALE))
    __rmul__ = __mul__

    def __truediv__(self, other):
        b = interval(other)
        if b.lo<=0<=b.hi: raise ZeroDivisionError
        return self*I(SCALE*SCALE//b.hi,ceildiv(SCALE*SCALE,b.lo))

    def __rtruediv__(self, other):
        return interval(other)/self

    def monotone(self,name):
        with localcontext() as ctx:
            ctx.prec=max(72,len(str(abs(self.lo)))+5,len(str(abs(self.hi)))+5)
            left=getattr(Decimal(self.lo)/SCALE,name)().next_minus()*SCALE
            right=getattr(Decimal(self.hi)/SCALE,name)().next_plus()*SCALE
            return I(int(left.to_integral_value(rounding=ROUND_FLOOR)),int(right.to_integral_value(rounding=ROUND_CEILING)))

    def bounds(self):
        return [str(Decimal(x)/SCALE) for x in (self.lo,self.hi)]


def interval(n):
    return n if isinstance(n,I) else I(n)


PI=I(3141592653589793238462643,3141592653589793238462644)
L=I(Fraction(23,2))


def kernel(x):
    if x.lo>=L.hi: return I(0)
    assert x.hi<=L.lo
    z=x/L; u=PI*z; negsquare=-(u*u)
    co=I(1); si=u; tc=I(1); ts=u
    for k in range(1,20):
        tc=tc*negsquare/((2*k)*(2*k-1)); co=co+tc
        ts=ts*negsquare/((2*k+1)*(2*k)); si=si+ts
    # The first omitted term for both alternating tails is below one scale unit.
    # pi<22/7, (22/7)^40/40!<10^-24.
    co=I(co.lo-1,co.hi+1);si=I(si.lo-1,si.hi+1)
    return (1-z)*co+si/PI
