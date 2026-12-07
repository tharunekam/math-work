"""Exact extrapolated H(1) of a polynomial's decimal edge transform."""
from fractions import Fraction as F
from math import isqrt


def phase(q):
    """Eventual residue of 10^k mod q when k is 0 mod the coprime part's order."""
    u = q
    for p in (2, 5):
        while u % p == 0:
            u //= p
    s = q // u
    return 0 if u == 1 else s * pow(s, -1, u)


def low(x):
    return x.numerator * pow(x.denominator, -1, 10) % 10


def shift(x):
    return (x - low(x)) / 10


def edge_delta(x, y):
    """Difference of the two 10-adic edge values when x−y is an integer."""
    assert (x-y).denominator == 1
    s = 0
    scale = 1
    while x != y:
        a, b = shift(x), shift(y)
        if a == x and b == y:
            break
        s += scale * (abs(low(x)-low(a)) - abs(low(y)-low(b)))
        scale *= 10
        x, y = a, b
    return s


def finite_phi_delta(d, x, e, y):
    """Subtract padded fractional edge maps when the ordinary tails coincide."""
    scale = 10
    s = F(0)
    while True:
        x *= 10
        y *= 10
        a, b = x // 1, y // 1
        s += F(abs(d-a) - abs(e-b), scale)
        x, y = x-a, y-b
        if x == y and a == b:
            return s
        d, e = a, b
        scale *= 10


def block(d, lam, mu):
    r = (lam * phase(lam.denominator)) % 1
    if r == 0 and mu < 0:
        # A negative edit to a terminating prefix borrows across its entire
        # zero tail. Start with the lower expansion instead, ending in nines.
        assert lam > 0 and mu.denominator == 1
        z, scale, head = lam, 10, F(0)
        while z != 1 or d != 9:
            t=10*z
            digit=-((-t)//1)-1
            head+=F(abs(d-digit),scale)
            d,z,scale=digit,t-digit,scale*10
        return head + edge_delta(mu,F(-1))
    return finite_phi_delta(d,lam,low(-r),r) + edge_delta(mu,-r)


def transform_value(p):
    """p is a low-coefficient-first list; P must be integral on this phase."""
    p = list(map(F,p))
    c = [F(0) for _ in range(2*len(p)-1)]
    for i, x in enumerate(p):
        c[i] += x/2
        for j,y in enumerate(p):
            c[i+j] += x*y/2
    q = 1
    from math import lcm
    for x in c:
        q = lcm(q,x.denominator)
    xp = phase(q)
    errors = []
    for i in range(len(c)):
        frac = sum(z * pow(xp,j,q) for j,z in enumerate(c[i:])) % 1
        if frac == 0 and next((t for t in reversed(c[:i]) if t),0) < 0:
            frac = F(1)
        errors.append(frac)
    assert errors[0]==0
    errors.append(F(0))
    mu = [x-a for x,a in zip(c,errors)]
    answer = sum(block(low(mu[i+1]) if i+1<len(mu) else 0, errors[i+1], mu[i]) for i in range(len(c)))
    # The augmented high-to-zero edge is absent from ordinary D.
    lead=c[-1]
    scale=F(1)
    while lead < scale:
        scale/=10
    while lead >= 10*scale:
        scale*=10
    if lead/scale == lead//scale:
        if next((z for z in reversed(c[:-1]) if z),0)<0:
            lead -= scale/100
            if lead<scale:
                scale/=10
    answer -= scale * (lead//scale)
    return answer


def square(x):
    return x>=0 and isqrt(x.numerator)**2 == x.numerator and isqrt(x.denominator)**2 == x.denominator


if __name__=='__main__':
    p=[F(-1,3),F(-628,303),F(22,303),0,F(10,3)]
    assert transform_value(p)==10
    print(transform_value(p))
