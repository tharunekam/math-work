"""Exactly classify intersecting branch pairs when the two extra leading coefficients match."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json, sys
from effective_quad import known_factors, linear_convolution, marks, model, quadratic, sf

def remove_factor(poly, u):
    quotient = [poly[0]]
    for value in poly[1:-1]:
        quotient.append(value - u * quotient[-1])
    assert poly[-1] == u * quotient[-1]
    return quotient

def possible_coeffs(a, t, m, n, u, v, shared):
    f = linear_convolution(quadratic(a, t, m, n, u), quadratic(a, t, m, n, v))
    C, B, A = remove_factor(remove_factor(f, shared), shared)
    s = isqrt(A)
    assert s * s == A and A > 0
    delta = B * B - 4 * A * C
    assert delta > 0
    divisors = [1]
    for prime, exp in known_factors(delta).items():
        divisors = [e * prime ** i for e in divisors for i in range(exp + 1)]
    found = set()
    for z in divisors:
        for f in (z, -z):
            g = delta // f
            if (g - f) % (4 * s):
                continue
            b, rem = divmod(f + g - 2 * B, 4 * A)
            if rem == 0 and b > 0:
                found.add(b)
    return found

def solve(amax, tmax, pmax, qmax, xmax, control, out):
    hist = Counter()
    found = defaultdict(dict)
    for a in range(1, amax + 1):
        groups = defaultdict(list)
        for x in range(1, xmax + 1):
            groups[sf(1 + a * x)].append(x)
        for t in range(1, tmax + 1):
            for P in range(1, pmax + 1):
                for Q in range(1, qmax + 1):
                    if gcd(P, Q) != 1:
                        continue
                    n = P * P
                    m = Q * Q * (1 + a * t)
                    if m == n:
                        continue
                    for xs in groups.values():
                        for u, v in combinations(xs, 2):
                            if t in (u, v):
                                continue
                            shared = u if n * (v - t) * u == m * (u - t) * v else v if n * (u - t) * v == m * (v - t) * u else 0
                            if not shared:
                                continue
                            hist['intersecting'] += 1
                            if (m - n) % t or (m - n) // t % gcd(m, n):
                                hist['empty_by_integrality'] += 1
                                continue
                            hist['discriminants'] += 1
                            hits = {}
                            for b in possible_coeffs(a, t, m, n, u, v, shared):
                                abc = model(a, t, m, n, b)
                                w = marks(abc, (t, u, v))
                                if w:
                                    hits[b] = w
                                    found[abc].update(w)
                            hist['incidences'] += len(hits)
                            if control:
                                direct = {b: w for b in range(1, control + 1) if (w := marks(model(a, t, m, n, b), (t, u, v)))}
                                assert direct == {b: w for b, w in hits.items() if b <= control}
    with Path(out).open('w') as f:
        for abc, xs in sorted(found.items()):
            print(json.dumps([abc, None, sorted(xs.items())], separators=(',', ':')), file=f)
    print('a,t,P,Q,x,control', amax, tmax, pmax, qmax, xmax, control, 'cases', dict(hist), 'models', len(found), flush=True)
if __name__ == '__main__':
    solve(*map(int, sys.argv[1:7]), sys.argv[7])
