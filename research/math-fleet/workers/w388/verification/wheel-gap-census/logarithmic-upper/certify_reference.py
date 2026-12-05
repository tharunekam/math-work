"""Directed rational certification of the Jacobsthal reference margin.

Rahil Banthia identified the numerical target in erdos-687-log-gain v0.2.0.
The positive delay-weight enclosures are constructed from OpenAI's derivative
identity. All decisions below use integers or fractions. Decimal strings in
the report are outward-rounded endpoint displays.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial
import json


def log_bounds(value, terms=18):
    """Bracket the natural logarithm of a rational >=1 using the atanh series."""
    assert value >= 1
    power_of_two = 0
    while value >= 2:
        value /= 2
        power_of_two += 1

    def atanh_series(r):
        lower = 2 * sum(r ** (2*j+1) / (2*j+1) for j in range(terms))
        error = 2 * r ** (2*terms+1) / ((2*terms+1)*(1-r*r))
        return lower, lower + error

    log_two = atanh_series(F(1, 3))
    lower, upper = atanh_series((value-1)/(value+1))
    return lower + power_of_two*log_two[0], upper + power_of_two*log_two[1]


@lru_cache(maxsize=None)
def integrate_monomial(k, exponent):
    """Integral from y to 2 of x^k log(2/x)^exponent, as y-monomials."""
    if k == -1:
        return {(0, exponent+1): F(1, exponent+1)}
    if exponent == 0:
        return {(0, 0): F(2)**(k+1)/(k+1), (k+1, 0): F(-1, k+1)}
    out = defaultdict(F)
    out[k+1, exponent] -= F(1, k+1)
    for monomial, coefficient in integrate_monomial(k, exponent-1).items():
        out[monomial] += F(exponent, k+1)*coefficient
    return dict(out)


def loss_polynomial(m):
    """Exact integral for the m-th OAI omission, a polynomial in log(2)."""
    def linear_form(length):
        return [(i, 2 if i == length-1 else 1) for i in range(length)]

    upper = linear_form(m)
    lower = [] if m == 1 else ([(-1, 2)] if m == 2 else linear_form(m-2))
    monomials = defaultdict(F)
    for terms, sign in ((upper, 1), (lower, -1)):
        for (i, a), (j, b), (k, c) in product(terms, repeat=3):
            counts = [0]*m
            for index in (i, j, k):
                if index >= 0:
                    counts[index] += 1
            monomials[tuple(counts)] += F(sign*a*b*c, 12)
        if m % 2 == 0:
            for i, coefficient in terms:
                counts = [0]*m
                if i >= 0:
                    counts[i] += 1
                monomials[tuple(counts)] -= sign*coefficient

    state = defaultdict(F)
    for powers, coefficient in monomials.items():
        exponents = [p-1 for p in powers]
        exponents[-1] -= 1
        state[exponents[0], 0, tuple(exponents[1:])] += coefficient
    for _ in range(m-1):
        following = defaultdict(F)
        for (k, exponent, rest), value in state.items():
            if value:
                for (new_k, new_exp), factor in integrate_monomial(k, exponent).items():
                    following[new_k+rest[0], new_exp, rest[1:]] += value*factor
        state = following
    coefficients = defaultdict(F)
    for (k, exponent, rest), value in state.items():
        assert not rest
        for (_, new_exp), factor in integrate_monomial(k, exponent).items():
            coefficients[new_exp] += value*factor
    return {key: value for key, value in coefficients.items() if value}


def signed_integral(through=9):
    low = F(69314718055994, 10**14)
    high = F(69314718055995, 10**14)
    lo, hi = log_bounds(F(2))
    assert F(2, 3) < low < lo <= hi < high
    cumulative_lower = F()
    cumulative_upper = F()
    for m in range(1, through+1):
        poly = loss_polynomial(m)
        cumulative_lower += sum(c*(low if c > 0 else high)**e for e, c in poly.items())
        cumulative_upper += sum(c*(high if c > 0 else low)**e for e, c in poly.items())

    # The coefficient of 1/m in the OAI factorial majorant is positive.
    # At q=through+1 its value bounds all subsequent values. The ratio of
    # consecutive positive factorial terms is largest at the first index q.
    q = through+1
    half_bracket = (F(q-1, q)/low**2 + F(3, 2*q)/low)/2
    initial = F((q+1)**2, factorial(q))*high**q
    ratio = high*F((q+2)**2, (q+1)**3)
    assert 0 < ratio < 1
    tail = half_bracket*initial/(1-ratio)
    return F(8, 3)-cumulative_upper-tail, F(8, 3)-cumulative_lower


def ceildiv(a, b):
    return -((-a)//b)


def mesh_mass(grid=32768, end=9):
    """Bound K=M's normalized positive deduction using fixed-point integers."""
    scale = 10**18
    size = end*grid+1
    even_lo, even_hi, odd_lo, odd_hi = ([0]*size for _ in range(4))
    even_lo[2*grid] = even_hi[2*grid] = 2*scale
    for i in range(grid, 3*grid+1):
        odd_lo[i] = odd_hi[i] = scale

    def log1p_reciprocal(i):
        # The exact atanh argument is grid/(2i+grid) <= 1/3.
        den = 2*i+grid
        t_lo = scale*grid//den
        t_hi = ceildiv(scale*grid, den)
        sq_lo = t_lo*t_lo//scale
        sq_hi = ceildiv(t_hi*t_hi, scale)
        power_lo, power_hi = t_lo, t_hi
        sum_lo, sum_hi = 0, 0
        for j in range(9):
            sum_lo += power_lo//(2*j+1)
            sum_hi += ceildiv(power_hi, 2*j+1)
            power_lo = power_lo*sq_lo//scale
            power_hi = ceildiv(power_hi*sq_hi, scale)
        tail_hi = ceildiv(power_hi*scale, 19*(scale-sq_hi))
        return 2*sum_lo, 2*(sum_hi+tail_hi)

    def deficits(i):
        lo_log, hi_log = log1p_reciprocal(i)
        lo_inv, hi_inv = scale*grid//i, ceildiv(scale*grid, i)
        ratio_num = i*i-grid*grid
        return (lo_inv-hi_log, hi_inv-lo_log,
                lo_inv-ceildiv(ratio_num*hi_log, i*i),
                hi_inv-ratio_num*lo_log//(i*i))

    prev = deficits(grid)
    lower, upper = 0, 0
    for i in range(grid+1, size):
        j = i-1
        # On [j/grid,i/grid], W(s-1)=s/(s-1)^2 and the opposite
        # weight decrease. Integration over width 1/grid cancels all
        # grid factors in the endpoint coefficient j/(j-grid)^2.
        if i > 2*grid:
            loss_hi = ceildiv(j*odd_hi[j-grid], (j-grid)**2)
            loss_lo = i*odd_lo[i-grid]//((i-grid)**2)
            even_lo[i] = max(0, even_lo[j]-loss_hi)
            even_hi[i] = even_hi[j]-loss_lo
        if i > 3*grid:
            loss_hi = ceildiv(j*even_hi[j-grid], (j-grid)**2)
            loss_lo = i*even_lo[i-grid]//((i-grid)**2)
            odd_lo[i] = max(0, odd_lo[j]-loss_hi)
            odd_hi[i] = odd_hi[j]-loss_lo
        assert 0 <= even_lo[i] <= even_hi[i] and 0 <= odd_lo[i] <= odd_hi[i]
        current = deficits(i)
        assert current[0] >= 0 and current[2] >= 0
        lower += odd_lo[i]*current[2]
        upper += odd_hi[j]*prev[3]
        if i > 2*grid:
            lower += even_lo[i]*current[0]
            upper += even_hi[j]*prev[1]
        prev = current

    # The remaining integral is positive. Since log(1+t)>=t-t^2/2,
    # d1<=1/(2s^2) and d2<=1/(2s^2)+1/s^3. Both weights decrease.
    remaining = (F(even_hi[-1], 2*end*scale)
                 + F(odd_hi[-1], scale)*(F(1, 2*end)+F(1, 2*end**2)))
    return F(lower, scale**2*grid), F(upper, scale**2*grid)+remaining


def formatted(value, places, upwards=False):
    denom = 10**places
    v = ceildiv(value.numerator*denom, value.denominator) if upwards else (
        value.numerator*denom//value.denominator)
    return f"{v//denom}.{v%denom:0{places}d}"


def certify():
    n = 128
    harmonic = sum(F(1, i) for i in range(1, n+1))
    exp_gamma_lo, exp_gamma_hi = F(178106, 100000), F(17811, 10000)
    assert log_bounds(n*exp_gamma_lo)[1] < harmonic-F(1, 2*n)
    assert harmonic < log_bounds(F(2*n+1, 2)*exp_gamma_hi)[0]
    i_lo, i_hi = signed_integral()
    k_lo, k_hi = mesh_mass()
    assert 0 < k_lo <= k_hi < 2
    m_lo = 2*exp_gamma_lo*(2-k_hi)
    m_hi = 2*exp_gamma_hi*(2-k_lo)
    q_lo = 2*i_lo/m_hi-F(1, 100)
    q_hi = 2*i_hi/m_lo-F(1, 100)
    assert i_lo > F(3593446, 10**7)
    assert k_lo > F(7185595, 10**7)
    assert m_hi < F(4564748, 10**6)
    assert q_lo > F(1843, 12500)
    return {"status": "verified rational endpoints", "grid_per_unit": 32768,
            "end": 9, "loss_terms": 9,
            "reference_sources": [
                "openai/math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb",
                "anotb/erdos-687-log-gain@1b78f00d1768d89b44c1c0e077a87b4d5bc76d1e"],
            "intervals": {name: [formatted(a, 10), formatted(b, 10, True)]
                          for name, a, b in [("I", i_lo, i_hi), ("K", k_lo, k_hi),
                                             ("M_g", m_lo, m_hi), ("Q", q_lo, q_hi)]},
            "certified_log_exponent_gain": "1843/12500"}


if __name__ == "__main__":
    print(json.dumps(certify(), indent=2))
