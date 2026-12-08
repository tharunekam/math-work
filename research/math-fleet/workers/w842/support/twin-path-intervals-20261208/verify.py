"""Verify the combined twin-path and mixed four/five-slot bounds on a finite target range."""
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt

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



X = F(17,20)
Y = F(1,101)
Z4 = 1+Y*((1+X)**4-1)
Z5 = 1+Y*((1+X)**5-1)
UP_Z4 = upper_rational(Z4)
UP_RATIO = upper_rational(Z5/Z4)
UP_INV_X = upper_rational(1/X)


def triangular(k):
    return k*(k-1)//2


def order(m):
    return (1+isqrt(8*m+1))//2+1


def check_mixed(m, k):
    deficit = triangular(k)-m
    s = (k-2)//(deficit+1)
    h = 2 if (m-2-triangular(k))%2 else 3
    target = m-h
    S = k+1
    r = (triangular(S)-target+1)//2
    n = order(100*m-2)
    if triangular(n-1) == 100*m-2:
        n -= 1
    q = n//4
    assert triangular(n-1) < 100*m-2 <= triangular(n)
    assert 3 <= s and ((k-1+s-1)//s >= deficit+2)
    assert triangular(k-1) < m-3 and (target-triangular(k))%2 == 1
    assert triangular(S)-2*(r-1) > target
    extra = (2*q+s-1)//s+38
    assert extra <= q and q > 100
    # Every larger q also has ceil(2q/s)+38 <= q.
    assert (s-2)*q >= 39*s
    continuous = (4+F(2,s))*q
    slope_numerator = 2*q*(Y*((1+X)**5-1))**2 + S
    slope_denominator = 3*r*continuous/(continuous+38)
    assert slope_numerator < slope_denominator, (m,"slope")
    upper = power(UP_Z4,4*q)
    upper = multiply(upper,power(UP_RATIO,4*(extra+1)))
    upper = multiply(upper,power((101,0),S))
    upper = multiply(upper,power(UP_INV_X,4*r))
    top = 4*q+(2*q)//s+38
    assert below(upper,comb(top,r)**3), (m,"occupancy")


def run(lower=64880, upper=399999):
    assert 64880 <= lower <= upper <= 399999
    counts = Counter()
    for m in range(lower,upper+1):
        k = order(m)
        assert triangular(k-1) <= m < triangular(k)
        if k >= 74 and (k%2 == 0 or k%3 == 0 or m <= triangular(k+1)-2*(3*k//4)+1):
            counts["original_intervals"] += 1
        elif k >= 362 and m <= triangular(k+1)-2*(9*k//16 if k<675 else 14*k//25)+1:
            counts["mixed_intervals"] += 1
        elif k >= 33 and 1 <= triangular(k)-m <= 8:
            counts["triangular_offsets"] += 1
        else:
            check_mixed(m,k)
            counts["twin_path_and_mixed"] += 1
    assert sum(counts.values()) == upper-lower+1
    print(dict(lower=lower,upper=upper,**counts))


if __name__ == "__main__":
    run()
