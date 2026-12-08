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


def verify(k):
    s, r = k+2, 2*k//3+1
    slots = 5*((s+3)//4)
    numerator = comb(4*k,s)*comb(slots,r)**4
    denominator = comb(5*k,r)**3
    if numerator >= denominator:
        raise ValueError("initial dense bound is too large")
    up, down = [], []
    for n, n_step, take, take_step, power in [
            (4*k,48,s,12,1), (slots,15,r,8,4), (5*k,60,r,8,-3)]:
        a,b = ratio_factors(n,n_step,take,take_step)
        if power < 0:
            a,b = b,a
        up.extend(a*abs(power))
        down.extend(b*abs(power))
    p,q = polynomial(up),polynomial(down)
    if len(p)!=len(q) or not all(a<b for a,b in zip(p,q)):
        raise ValueError("the ratio polynomial lacks strict coefficient dominance")
    return len(p)


if __name__ == "__main__":
    for base in (54,57,60,63):
        print(base, verify(base), "positive coefficients")
