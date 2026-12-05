"""Exact rational enclosures for L(E,1) and the registered real period / 8 of 32.a3."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
import json

SCALE = 10**66
CUTOFF = 128


def down(x):
    return Q((x.numerator*SCALE)//x.denominator, SCALE)


def up(x):
    return -down(-x)


def arctan_inverse(d, even_index):
    """The alternating partial sums at even and odd indices bracket arctan(1/d)."""
    assert even_index % 2 == 0 and d > 1
    upper = sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(even_index+1))
    lower = upper - Q(1, (2*even_index+3)*d**(2*even_index+3))
    return lower, upper


def pi_interval():
    a_lo, a_hi = arctan_inverse(5, 52)
    b_lo, b_hi = arctan_inverse(239, 16)
    return down(16*a_lo - 4*b_hi), up(16*a_hi - 4*b_lo)


def exp_negative(x):
    assert 0 < x < 2
    # The Taylor terms decrease strictly from k=1 on.
    even = sum((-x)**k/factorial(k) for k in range(75))
    return down(even - x**75/factorial(75)), up(even)


def coeffs(limit):
    """Count affine points at odd p, add infinity, then expand the reciprocal Euler factor."""
    coeff = [0] + [1]*limit
    primes = []
    for p in range(2, limit+1):
        if any(p % q == 0 for q in primes if q*q <= p):
            continue
        primes.append(p)
        if p == 2:
            for n in range(2,limit+1,2):
                coeff[n] = 0
            continue
        squares = [0]*p
        for y in range(p):
            squares[(y*y) % p] += 1
        points = 1 + sum(squares[(x**3-x) % p] for x in range(p))
        trace = p + 1 - points
        assert trace**2 <= 4*p
        previous, current, power = 1, trace, p
        while power <= limit:
            for n in range(power, limit+1, power):
                if (n//power) % p != 0:
                    coeff[n] *= current
            previous, current, power = current, trace*current-p*previous, power*p
    return coeff


def decimal_interval(a, b, digits):
    scale = 10**digits
    def fixed(k):
        whole, frac = divmod(k, scale)
        return str(whole) + "." + str(frac).zfill(digits)
    return [fixed((a.numerator*scale)//a.denominator), fixed(-((-b.numerator*scale)//b.denominator))]


def main():
    pi_lo, pi_hi = pi_interval()
    r = isqrt(2*SCALE**2)
    assert r*r < 2*SCALE**2 < (r+1)**2
    sqrt_lo, sqrt_hi = Q(r,SCALE), Q(r+1,SCALE)
    t_lo, t_hi = down(pi_lo/(2*sqrt_hi)), up(pi_hi/(2*sqrt_lo))
    q_lo, q_hi = exp_negative(t_hi)[0], exp_negative(t_lo)[1]
    assert 0 < q_lo < q_hi < Q(1,3)
    a = coeffs(CUTOFF)
    assert a[1:20:4] == [1,-2,-3,6,2]
    l_lo = l_hi = Q(0)
    pow_lo = pow_hi = Q(1)
    for n in range(1, CUTOFF+1):
        pow_lo, pow_hi = down(pow_lo*q_lo), up(pow_hi*q_hi)
        x, y = Q(2*a[n], n)*pow_lo, Q(2*a[n], n)*pow_hi
        l_lo += min(x,y)
        l_hi += max(x,y)
    tail = Q(4, 3**(CUTOFF+1)) / (1-Q(1,3))
    l_lo, l_hi = down(l_lo-tail), up(l_hi+tail)

    order = 240
    partial = sum(Q(comb(2*k,k)**2, 32**k) for k in range(order+1))
    period_lo = down(pi_lo*partial/(4*sqrt_hi))
    period_hi = up(pi_hi*(partial+Q(1,2**order))/(4*sqrt_lo))
    assert 0 < l_lo < l_hi and 0 < period_lo < period_hi
    assert max(l_lo,period_lo) <= min(l_hi,period_hi)
    gap = max(l_hi-period_lo, period_hi-l_lo)
    assert gap < Q(1,10**58)
    result = {"curve":"32.a3, y²=x³−x","coefficients_through":CUTOFF,
              "coefficient_vector_a1_onward":a[1:],"period_series_last_index":order,
              "q":decimal_interval(q_lo,q_hi,62),"L_at_one":decimal_interval(l_lo,l_hi,60),
              "registered_period_over_eight":decimal_interval(period_lo,period_hi,60),
              "absolute_discrepancy_upper_bound":"1e-58",
              "Mellin_formula_source":"https://wstein.org/edu/Fall2002/124/stein/main-05-2003.pdf",
              "arithmetic_comparison":"https://www.lmfdb.org/EllipticCurve/Q/32/a/3"}
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
