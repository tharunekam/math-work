"""Integer necessary conditions for uniform two-exterior odd leave squares."""
from math import isqrt


def square(n):
    return isqrt(n) ** 2 == n


def exterior_bound(q, s):
    y = 2 * (q + 1) * (s - 2 * q - 2) - s
    return y <= 0 or y * y <= s * s * (4 * s - 3)


def min_rank(dimension, energy, cap, required_sum=None):
    """Rank of cap*I - M^2, using the trace and irrational endpoint conjugacy."""
    if energy < 0:
        return dimension + 1
    lower = (energy + cap - 1) // cap if cap else 0
    if required_sum is not None:
        # rho*(rho*cap - energy) >= required_sum**2.
        while lower * (lower * cap - energy) < required_sum * required_sum:
            lower += 1
        lower += (dimension - lower) % 2
    return lower


def scan(q):
    assert q >= 2 and q % 2 == 0
    H = q*q + q + 1
    S = max(s for s in range(2*q+2,6*q+10) if exterior_bound(q,s))
    P = max((q*(q+1)+7)//4, (S*H + 4*(S-4)-1)//(4*(S-4)))
    stop = q*(q+1)//2+1
    best = None
    for p in range(P,stop+1):
        r0 = min_rank(p-1,H-p,q,None if square(q) else p-q-1)
        r1 = min_rank(p,3*p,q+4,None if square(q+4) else -p)
        r2 = min_rank(2*p,2*p,q+2,0 if not square(q+2) else None)
        used = 1+r0+r1+r2
        if max(r0-p+1,r1-p,r2-2*p)>0:
            continue
        if best is None or used<best[0]:
            best=(used,p,r0,r1,r2)
    return S,best


if __name__ == '__main__':
    possible = []
    for q in range(2,72,2):
        s,best=scan(q)
        consistent = best is not None and best[0] <= s
        if consistent:
            possible.append(q)
        print(q,s,best,'possible' if consistent else 'excluded')
    assert possible == list(range(2,20,2))
