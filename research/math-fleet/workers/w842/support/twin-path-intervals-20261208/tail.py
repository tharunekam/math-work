"""A uniform mixed-slot calculation for all large Erickson targets."""
from fractions import Fraction as F
from math import comb

BITS = 96


def upper_mantissa(m, e):
    shift = max(0, m.bit_length()-BITS)
    return ((m+(1 << shift)-1) >> shift, e+shift)


def upper_rational(value):
    n, d = value.numerator, value.denominator
    shift = max(0, BITS+d.bit_length()-n.bit_length())
    return upper_mantissa(((n << shift)+d-1)//d, -shift)


def multiply(left, right):
    return upper_mantissa(left[0]*right[0], left[1]+right[1])


def power(value, n):
    out = (1, 0)
    while n:
        if n % 2:
            out = multiply(out, value)
        value = multiply(value, value)
        n //= 2
    return out


def below(bound, target):
    m, e = bound
    return m < target << (-e) if e < 0 else m << e < target



def verify():
    x = F(17,20)
    t = F(249,100)
    N = 4*t
    v = 1/(2*N)
    z = 1+((1+x)**4-1)/101
    ratio = (1+((1+x)**5-1)/101)/z
    nu = 1/(64*x*x)
    D_factor = ratio**23*nu
    assert D_factor < F(31,200)
    assert 64*t/7 <= 23
    assert 2*t*(((1+x)**5-1)/101)**2 + F(896,895) < F(3,2)*(N*895)/(N*895+38)
    assert (N-F(57,100))/F(57,100) > 16
    assert 4*895*t > 100
    # 100*(T(k)-3k/25)-2 - T(4tk+3) is positive for k >= 895.
    quadratic = F(50)-N*N/2
    linear = -62-F(5,2)*N
    assert quadratic > 0 and quadratic*895+linear > 0
    assert quadratic*895**2+linear*895-5 > 0

    constant_part = ratio**179*nu**3*D_factor**9
    raw = upper_rational(constant_part)
    z_up, x_up = upper_rational(z), upper_rational(1/x)
    cutoff = 6500
    for k in range(895,cutoff,2):
        ell = (k-1)//2
        top = 249*k//25+38
        bound = multiply(raw,power(z_up,(249*k+24)//25))
        bound = multiply(bound,power((101,0),k+1))
        bound = multiply(bound,power(x_up,4*ell))
        assert below(bound,comb(top,ell)**3), k

    # C^2 and R^50 eliminate the fractional exponents in the mode estimate.
    C_squared = (z*constant_part*101/(1-v)**3)**2*((1-v)/v)**3
    R_to_50 = z**498*101**50*x**(-100)*(1-v)**1494*(v/(1-v))**75
    rate = F(9951,10000)
    assert C_squared < F(1,40)**2
    assert R_to_50 < rate**50
    assert (N*cutoff+1)**3*rate**cutoff < 40
    assert rate*((N*(cutoff+1)+1)/(N*cutoff+1))**3 < 1
    print(f"{len(range(895,cutoff,2))} odd orders, then one rational tail")


if __name__ == "__main__":
    verify()
