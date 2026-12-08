"""Verify the uniform binomial inequality for the three-pair construction."""
from math import comb


def ratio_factors(n, n_step, r, r_step):
    # Ratio of adjacent values of binom(n+n_step*t, r+r_step*t).
    numerator = [(n+j, n_step) for j in range(1, n_step+1)]
    denominator = [(r+j, r_step) for j in range(1, r_step+1)]
    denominator += [(n-r+j, n_step-r_step) for j in range(1, n_step-r_step+1)]
    return numerator, denominator


def polynomial(factors):
    coefficients = [1]
    for a, b in factors:
        following = [0] * (len(coefficients)+1)
        for i, value in enumerate(coefficients):
            following[i] += a*value
            following[i+1] += b*value
        coefficients = following
    return coefficients


def strictly_decreasing(terms):
    up, down = [], []
    for n, n_step, take, take_step, power in terms:
        a,b = ratio_factors(n,n_step,take,take_step)
        if power < 0:
            a,b = b,a
        up.extend(a*abs(power))
        down.extend(b*abs(power))
    p,q = polynomial(up),polynomial(down)
    if len(p)!=len(q) or not all(a<b for a,b in zip(p,q)):
        raise ValueError("the ratio polynomial lacks strict coefficient dominance")
    return len(p)


def verify(base, even):
    k = base
    s, r = (k+2, k+1) if even else (k+1, 3*k//4+1)
    r_step = 4 if even else 3
    a, extra = divmod(s,4)
    numerator = comb(4*k,s)*comb(7*a,r)**(4-extra)*comb(7*(a+1),r)**extra
    if numerator >= comb(7*k,r)**3:
        raise ValueError("initial dense bound is too large")
    return strictly_decreasing([
        (4*k,16,s,4,1), (7*a,7,r,r_step,4-extra),
        (7*(a+1),7,r,r_step,extra), (7*k,28,r,r_step,-3)])


if __name__ == "__main__":
    for even, bases in ((True,(74,76)), (False,(74,75,76,77))):
        for base in bases:
            print("even interval" if even else "lower interval",
                  base, verify(base,even), "positive coefficients")
