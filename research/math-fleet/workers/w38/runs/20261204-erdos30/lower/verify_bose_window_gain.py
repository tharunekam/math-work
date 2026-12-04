#!/usr/bin/env python3
"""Exact relative difference, variance and one-sided Bose window checks."""
from itertools import accumulate
from math import gcd
import json


def binary_set(q, polynomial):
    # The chosen power table must consist of all the nonzero field residues.
    size = q*q
    powers = []
    x = 1
    for _ in range(size - 1):
        powers.append(x)
        x <<= 1
        if x & size:
            x ^= polynomial
    assert x == 1 and sorted(powers) == list(range(1, size))
    log = {v: i for i, v in enumerate(powers)}
    subfield = [0] + powers[::q+1]
    return sorted(log[x ^ powers[1]] for x in subfield)


def prime_set(p):
    # F_p[T]/(T^2-d) with d a nonsquare. Enumerate x+yT as x+p*y.
    squares = {i*i % p for i in range(p)}
    d = next(x for x in range(2, p) if x not in squares)
    size = p*p
    for g in range(p, size):
        c, e = g % p, g // p
        powers = [1]
        x, y = c, e
        while x + p*y != 1:
            powers.append(x + p*y)
            x, y = (c*x + d*e*y) % p, (e*x + c*y) % p
            assert len(powers) < size
        if len(powers) == size - 1:
            break
    else:
        raise AssertionError("No primitive generator")
    assert sorted(powers) == list(range(1, size))
    log = {v: i for i, v in enumerate(powers)}
    return sorted(log[(c+i) % p + p*e] for i in range(p))


def verify(q, base):
    m = q*q - 1
    units = [a for a in range(1, m) if gcd(a, m) == 1]
    full = q <= 11
    if not full:
        units = sorted({1, units[len(units)//3], units[len(units)//2], units[-1]})
    window_lengths = (list(range(1, m)) if full else
                      sorted({1, 2, m//2, m-1} | {r*q for r in range(1, (q-1)//2+1)}))
    window_count = shift_count = large_r = 0
    for a in units:
        points = {(a*x) % m for x in base}
        assert len(points) == q
        counts = [0]*m
        for x in points:
            for y in points:
                counts[(x-y) % m] += 1
        assert counts[0] == q
        assert all(counts[j] == (0 if j % (q+1) == 0 else 1) for j in range(1, m))
        # Exact cyclic convolution supplies both the trivial coefficient and all
        # nontrivial Fourier magnitudes used in the proof by character orthogonality.
        bits = [int(x in points) for x in range(m)]
        prefix = list(accumulate(bits + bits, initial=0))
        for k in window_lengths:
            y = [prefix[t+k] - prefix[t] for t in range(m)]
            total = sum(y)
            assert total == q*k
            u = k % (q+1)
            var_scaled = m*sum(v*v for v in y) - total**2
            assert (q+1)*var_scaled == (q+1)*q*k*(m-k) - m*u*(q+1-u)
            neg, pos = total - m*min(y), m*max(y) - total
            assert var_scaled <= neg*pos
            step = min(k, m-k, q//2)
            assert neg >= step*(q-step) and pos >= step*(q-step)
            if q > 2:
                # sin/pi bound with 2/pi > 7/11, no floating-point arithmetic.
                rhs = 49*q*min(k, m-k)**2
                assert 121*neg**2 >= rhs and 121*pos**2 >= rhs
            # H_floor(m/2) <= 1 + log m <= 1 + ceil(log2 m).
            upper_squared = q*m*m*(1 + (m-1).bit_length())**2
            assert max(neg, pos)**2 <= upper_squared
            if k % q == 0:
                r = k // q
                if r*r >= 4*q and 2*r <= q-1:
                    assert min(y) <= r-2
                    assert max(q-v for v in y) >= q-r+2
                    large_r += 1
            window_count += 1
            shift_count += m
    return dict(q=q, primitive_affine_unit_multipliers_tested=len(units),
                lengths_per_multiplier=len(window_lengths), length_multiplier_cases=window_count,
                cyclic_translations_tested=shift_count, midpoint_extra_two_cases=large_r)


def main():
    sets = {2:binary_set(2,7), 3:prime_set(3), 4:binary_set(4,19),
            5:prime_set(5), 7:prime_set(7), 8:binary_set(8,67), 11:prime_set(11),
            16:binary_set(16,285), 17:prime_set(17), 31:prime_set(31), 61:prime_set(61)}
    reports = [verify(q, base) for q, base in sets.items()]
    print(json.dumps(dict(status="PASS", arithmetic="exact integers",
                          scope="All unit multipliers and lengths for q<=11. Four representative "
                                "unit multipliers and the listed length family for larger q.",
                          reports=reports), indent=2))


if __name__ == "__main__":
    main()
