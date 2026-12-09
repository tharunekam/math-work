#!/usr/bin/env python3
"""Exact arithmetic cross-checks for the all-rank nonsquare first-pole bound.

The theorem is proved in uniform-first-pole-neighborhood.md.  These tests
are not the proof of the universal quantifiers and are not a Lean verdict.
The direct event-flow calculation does not use the normalized recurrence.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb, factorial, prod
import json


@dataclass(frozen=True)
class Gaussian:
    re: F = F(0)
    im: F = F(0)

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Gaussian) else Gaussian(F(x))

    def __add__(self, x):
        x = self.coerce(x)
        return Gaussian(self.re + x.re, self.im + x.im)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __sub__(self, x):
        return self + (-self.coerce(x))

    def __rsub__(self, x):
        return self.coerce(x) + (-self)

    def __mul__(self, x):
        x = self.coerce(x)
        return Gaussian(self.re*x.re - self.im*x.im,
                        self.re*x.im + self.im*x.re)

    __rmul__ = __mul__

    def abs2(self):
        return self.re*self.re + self.im*self.im

    def __truediv__(self, x):
        x = self.coerce(x)
        return self * Gaussian(x.re/x.abs2(), -x.im/x.abs2())

    def __rtruediv__(self, x):
        return self.coerce(x) / self


def scale(k, m, n, i, d):
    return F(m*n*(i-d), k*(n-k+i)*(m-d))


def direct(k, m, n, delta):
    """Positive event-flow recurrence, with no no-death normalization."""
    u = 1 - delta
    previous = [Gaussian(F(1))]
    for i in range(1, k+1):
        row = []
        carry = Gaussian()
        for d in range(i+1):
            arriving = carry + (previous[d] if d < i else 0)
            hold = arriving / (1 - scale(k, m, n, i, d)*u)
            row.append(F(m-i, m-d)*hold)
            carry = F(i-d, m-d)*hold
        previous = row
    original = sum(previous, Gaussian())
    refs = [scale(k, m, n, i, 0) for i in range(1, k+1)]
    refs += [scale(k, m, n, k, d) for d in range(1, k)]
    return original * prod((1-a*u for a in refs), start=Gaussian(F(1)))


def normalized(k, m, n, delta):
    """No-death-normalized queue, including its regular value at delta=0."""
    previous = [F(1)]
    rows = [previous]
    for i in range(1, k+1):
        x = 1 - scale(k, m, n, i, 0)*(1-delta)
        row = [F(1)]
        for d in range(1, i+1):
            y = F(d, i)
            pivot = (1-y)*x + y*F(m-i, m)
            prior = previous[d] if d < i else 0
            row.append((x*prior + F(i-d+1, m)*row[-1])/pivot)
        rows.append(row)
        previous = row
    return rows


def majorant(i, m, d):
    return F(comb(i, d))*F(i, m-i)**d


def real_bound(k, m, n, delta):
    g = m-k
    p = F(factorial(k), k**k)
    rows = normalized(k, m, n, delta)
    assert all(0 <= q <= majorant(i, m, d)
               for i, row in enumerate(rows) for d, q in enumerate(row))
    beta = [F(0)] + [F(m*(k-d), d*g) for d in range(1, k+1)]
    factors = [1+b*delta for b in beta]
    h = delta*F(m*k, g)
    assert 0 <= h <= 1
    theta = F(k, m)
    weights = [comb(k, d)*theta**d*(1-theta)**(k-d) for d in range(k+1)]
    assert sum(weights) == 1
    r = F((k-1)*g, k*(g+1))
    rho = [F(0)] + [rows[-2][d]/(F(k-d, k)*majorant(k, m, d))
                     for d in range(1, k)] + [F(0)]
    assert all(0 <= rho[d] <= r**d for d in range(1, k+1))
    assert h*r/(1-r) == delta*k*(k-1)
    prefixes = [prod(factors[1:d+1]) for d in range(k+1)]
    tails = [prod(factors[d+1:]) for d in range(k+1)]
    for d in range(k+1):
        v = rows[-1][d]/majorant(k, m, d)
        source = 1 + sum(delta*beta[j]*rho[j]*prefixes[j-1]
                         for j in range(1, d+1))
        assert prefixes[d]*v == source
        assert tails[d] <= 1 + h*(F(k+1, d+1)-1)
    a = sum(w*t for w, t in zip(weights, tails))
    b = sum(delta*beta[j]*rho[j]*prefixes[j-1] for j in range(1, k+1))
    assert a <= 1 + delta*k*(k+1)
    assert b <= delta*k*(k-1)
    theta_bound = (1+delta*k*(k+1))*(1+delta*k*(k-1))
    assert theta_bound <= (1+delta*k*k)**2
    p0 = prod(F(m-i, m) for i in range(1, k+1))
    complement = p0*prod(1-scale(k,m,n,k,d)*(1-delta)
                        for d in range(1,k))*sum(rows[-1])
    formula = p*sum(weights[d]*tails[d]*(1+sum(
        delta*beta[j]*rho[j]*prefixes[j-1] for j in range(1,d+1)))
        for d in range(k+1))
    assert complement == formula
    assert p <= complement <= p*a*(1+b) <= p*theta_bound
    if delta:
        assert direct(k,m,n,Gaussian(delta)) == Gaussian(complement)
    else:
        assert complement == p
    return complement


def run():
    counts = dict(boards=0, scale_gaps=0, normalized_real_checks=0,
                  direct_real_agreements=0, complex_full_disk_checks=0,
                  complex_right_half_disk_checks=0)
    worst_real = F(0)
    worst_complex_sq = F(0)
    for k in range(2, 8):
        for g in sorted({1,2,k,k*k-1,k*k,k*k+1,10*k*k}):
            m = k+g
            for n in sorted({k,k+1,2*k,10*k}):
                counts['boards'] += 1
                p = F(factorial(k), k**k)
                for i in range(1,k+1):
                    for d in range(i+1):
                        a = scale(k,m,n,i,d)
                        assert 0 <= a <= 1
                        if a < 1:
                            assert 1-a >= F(1,k*k)
                            counts['scale_gaps'] += 1
                for delta in (F(0), F(1,5*k*k), F(1,3*k*k), F(1,2*k*k)):
                    f = real_bound(k,m,n,delta)
                    counts['normalized_real_checks'] += 1
                    counts['direct_real_agreements'] += bool(delta)
                    if delta == F(1,3*k*k):
                        worst_real = max(worst_real, f/p)
                # Rational points on each specified closed semicircle/circle.
                full = [(1,0),(-1,0),(0,1),(0,-1),(F(3,5),F(4,5)),
                        (F(-3,5),F(4,5))]
                right = [(1,0),(0,1),(0,-1),(F(3,5),F(4,5))]
                for radius, directions, label in (
                    (F(1,5*k*k), full, 'complex_full_disk_checks'),
                    (F(1,4*k*k), right, 'complex_right_half_disk_checks')):
                    for a,b in directions:
                        delta = Gaussian(radius*a,radius*b)
                        f = direct(k,m,n,delta)
                        sq = ((f-p)/p).abs2()
                        assert sq <= F(7,9)**2
                        assert f.abs2() >= (F(2,9)*p)**2
                        worst_complex_sq = max(worst_complex_sq, sq)
                        counts[label] += 1
    # Compact certified upper roundings, rather than enormous exact fractions.
    def ceil_scaled(x, scale=10**12):
        return (x.numerator*scale + x.denominator-1)//x.denominator
    return dict(status='pass', **counts,
                max_real_ratio_rounded_up_times_1e12=ceil_scaled(worst_real),
                max_complex_relative_error_squared_rounded_up_times_1e12=
                    ceil_scaled(worst_complex_sq),
                proof_scope='exact cross-checks only; universal proof is mathematical')


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
