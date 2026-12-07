"""Independent arithmetic checks for the j=1 obstruction. Python standard library."""
from fractions import Fraction
from math import isqrt


def seed(family, t):
    if family == "A":
        return t, -1
    if family == "B":
        return (t + 1) ** 2 + 1, -2
    raise ValueError(family)


def stage(family, t, i):
    d, previous = seed(family, t)
    a = d + 1
    current = a * t - 1 - previous
    for _ in range(1, i):
        next_k = (a * a - 2) * current - previous + 2 * d * a - 2
        previous, current = current, next_k
    return d, current, d * current + a * a


def euler_numerator(k, d):
    v = (k + 1) * ((k + 2) * d + 3 * k + 1) - d
    return (k + 1) * v * v - k + 1


def obstruction(d):
    u = d * d + d + 1
    w = d ** 3 + 3 * (d + 1) ** 2
    return u * (u * w - d ** 3) ** 2 - d ** 4 * (d * d + 3 * d + 1)


def forward_differences(values):
    first = []
    while values:
        first.append(values[0])
        values = [b - a for a,b in zip(values, values[1:])]
    return first


def coefficients(function, degree):
    # Reconstruct monomial coefficients from values at 0,...,degree by Newton's
    # formula. The basis polynomials are x(x−1)...(x−j+1)/j!.
    diffs = forward_differences([function(i) for i in range(degree + 1)])
    result = [Fraction(0)] * (degree + 1)
    basis = [Fraction(1)]
    for j, delta in enumerate(diffs):
        for i, val in enumerate(basis):
            result[i] += delta * val
        next_basis = [Fraction(0)] * (len(basis) + 1)
        for i, val in enumerate(basis):
            next_basis[i] -= j * val / (j + 1)
            next_basis[i + 1] += val / (j + 1)
        basis = next_basis
    assert all(x.denominator == 1 for x in result)
    return [int(x) for x in result]


def determinant(matrix):
    # Fraction-free elimination with exact division (Bareiss).
    a = [row[:] for row in matrix]
    sign, prev = 1, 1
    for k in range(len(a) - 1):
        pivot = next((j for j in range(k, len(a)) if a[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k],a[pivot] = a[pivot],a[k]
            sign = -sign
        for i in range(k + 1, len(a)):
            left = a[i][k]
            for j in range(k + 1, len(a)):
                num = a[k][k] * a[i][j] - left * a[k][j]
                a[i][j], remainder = divmod(num,prev)
                assert remainder == 0
            a[i][k] = 0
        prev = a[k][k]
    return sign * a[-1][-1]


def sylvester(first, second):
    m, n = len(first) - 1, len(second) - 1
    # Each column represents a translated polynomial. Its scalar product with
    # (1,x,...,x^(m+n-1)) is x^i * first(x) or x^i * second(x).
    columns = [[0]*i + first + [0]*(n-1-i) for i in range(n)]
    columns += [[0]*i + second + [0]*(m-1-i) for i in range(m)]
    return [list(row) for row in zip(*columns)]


def main():
    assert 3**10 > 2*5**5
    assert obstruction(1) == 4327
    assert all(4327 % p for p in range(2,isqrt(4327)+1))
    assert isqrt(4325)**2 != 4325
    print("Boundary d=1 gives prime divisor bound 4327 and nonsquare 4325")
    total = 0
    for family, base, step_degree in (("A",3,2),("B",1,4)):
        h_degree = 12 if family == "A" else 24
        h_at = lambda t: obstruction(seed(family,t)[0])
        h_coeff = coefficients(h_at, h_degree)
        assert h_coeff[-1] == 1
        for i in range(1,7):
            deg = step_degree*i + 1
            d_at = lambda t: stage(family,t,i)[2]
            if i == 6:
                values = [d_at(base+x)-h_at(base+x) for x in range(deg+1)]
                diffs = forward_differences(values)
                assert all(delta>0 for delta in diffs)
                print(f"{family}6  degree {deg}, D6-H at base {base} equals "
                      f"{diffs[0]}, all {len(diffs)} Newton coefficients positive")
                continue
            first_diffs = forward_differences([d_at(base+x) for x in range(deg+1)])
            assert all(delta>0 for delta in first_diffs)
            if stage(family,1,i)[1] % 2 == 0:
                print(f"{family}{i}  k is even for odd t")
                continue
            d_coeff = coefficients(d_at, deg)
            assert d_coeff[-1] == 1
            bound = abs(determinant(sylvester(d_coeff,h_coeff)))
            assert bound > 0
            cases = []
            t = base
            while d_at(t) <= bound:
                d,k,D = stage(family,t,i)
                remainder = euler_numerator(k,d) % D
                assert remainder != 0
                cases.append(remainder)
                t += 2
            total += len(cases)
            print(f"{family}{i}  determinant {bound}, t={base}..{t-2} odd, "
                  f"{len(cases)} failures of Euler divisibility, minimum remainder {min(cases)}")
    assert total == 83
    print("Total direct Euler numerator exclusions", total)


if __name__ == "__main__":
    main()
