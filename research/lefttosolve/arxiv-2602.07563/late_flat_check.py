"""Exact rational tests for the terminal mark and beta polarization identities."""

from fractions import Fraction as Q
from math import comb, factorial, prod

from check_flat_price_suffix import beta, physical_suffix


def zero_price_mark_coefficient(k, g, h):
    # Expansion of both factors of (1).
    ans = Q(0)
    for immediate in (0, 1):
        r = h - immediate
        if not 0 <= r <= k - 1:
            continue
        for j in range(k - r):
            ans += Q((-1) ** j * comb(k - 1, r) * comb(k - 1 - r, j) * factorial(r),
                     (g + r + immediate + j) ** (r + 1))
    return ans / beta(Q(g), k)


def mark_recursion(k, g):
    co = [Q(1)]
    for j in range(1, k + 1):
        nu = k + g - j
        co = [Q(nu, nu + r) * ((co[r] if r < len(co) else 0) + (co[r-1] if r else 0))
              for r in range(j + 1)]
    return co


def beta_diagonal(b, g, d, a, z):
    x = g / (1 - a)
    c = b + x
    vals = [Q(comb(d, h)) * prod((b + j)/(c + j) for j in range(h)) for h in range(d + 1)]
    yy = sum(v * z ** h for h, v in enumerate(vals))
    yp = sum(h * v * z ** (h - 1) for h, v in enumerate(vals) if h)
    ypp = sum(h * (h-1) * v * z ** (h - 2) for h, v in enumerate(vals) if h > 1)
    second = sum(v * (b+h) / (c+h) * z ** h for h, v in enumerate(vals))
    assert z*(1+z)*ypp+(c+(b+1-d)*z)*yp==d*b*yy
    assert (c + d)*second == b*yy + (1 + z)*yp
    return (1 - a)*yy + a * second


if __name__ == '__main__':
    nc = nd = 0
    for k in range(1, 16):
        for g in range(1, 6):
            assert mark_recursion(k, g) == [zero_price_mark_coefficient(k,g,h) for h in range(k+1)]
            nc += k+1
    for b in range(1, 9):
        for g in (1, 2, 5, 15):
            for d in range(b+1):
                for a in (Q(-2, 7), Q(1, 100), Q(3, 8)):
                    aa = 1-a
                    mark = Q(2, 3)
                    z = a / aa * mark
                    value = beta_diagonal(b, g, d, a, z) * beta(g/aa,b) / beta(Q(g),b) / aa**(b+1)
                    direct = sum(comb(d,j)*mark**j*(1-mark)**(d-j)*physical_suffix(b+d+g,b+d,d,j,a)
                                 for j in range(d+1))
                    assert value == direct
                    nd += 1
    print(f'{nc} rational zero-price survivor coefficients; {nd} rational beta diagonal, ODE, contiguous and physical comparisons')
