"""Enumerate every compatible proper even-field orbit and construct a unit realizing it."""
from functools import cache
from itertools import combinations
from math import gcd, lcm


def crt(a, m, b, n):
    g = gcd(m, n)
    assert (a - b) % g == 0
    t = (b - a) // g * pow(m // g, -1, n // g) % (n // g)
    return a + m * t, lcm(m, n)


@cache
def field_order(n):
    return (1 << n) - 1


def rotate(d, k, n):
    mask = field_order(n)
    k %= n
    d %= mask
    return ((d << k) & mask) | (d >> (n - k))


@cache
def orbit(d, n):
    d %= field_order(n)
    return min(rotate(d, j, n) for j in range(n))


@cache
def catalogue(n):
    h = n // 2
    assert h % 2
    M = field_order(n)
    data = {orbit(M-1,n): "inverse"}
    for j in range(1, (h+1)//2):
        if gcd(j,h) > 1:
            continue
        v = 1 << (2*j)
        for name, e in (("Gold", v+1), ("Kasami", v*v-v+1)):
            for family, d in ((name,e), ("reciprocal "+name, pow(e,-1,M))):
                c = orbit(d,n)
                assert c not in data
                data[c] = family
    return data


@cache
def targets(d, s, t):
    # Select one actual representative in each shared orbit with residue 1 mod 3.
    field = 2*s
    reduced = d % field_order(field)
    c = orbit(reduced,field)
    target = c if c % 3 == 1 else rotate(c,1,field)
    rotation = next(i for i in range(field) if rotate(reduced,i,field)==target)
    return c, rotation


def tuples(p,q,r):
    primes = (p,q,r)
    n = 2*p*q*r
    pairs = tuple(combinations(primes,2))
    fields = tuple(2*s*t for s,t in pairs)
    data = [catalogue(f) for f in fields]
    projected = [{d: (targets(d,s,t)[0], targets(d,t,s)[0])
                  for d in local} for local,(s,t) in zip(data,pairs)]
    by_p = {}
    by_qr = {}
    for b,(cp,cr) in projected[1].items():
        by_p.setdefault(cp,[]).append((b,cr))
    for c,signature in projected[2].items():
        by_qr.setdefault(signature,[]).append(c)

    H = lcm(*(field_order(f) for f in fields))
    M = field_order(n)
    other = M
    while (g := gcd(other,H)) > 1:
        other //= g
    global_patterns = {tuple(orbit(d % field_order(f), f) for f in fields)
                       for d in catalogue(n)}
    counts, outside = {}, {}
    for a,(cp,cq) in projected[0].items():
        for b,cr in by_p[cp]:
            for c in by_qr.get((cq,cr),[]):
                pattern = (a,b,c)
                family = data[0][a]
                assert family == data[1][b] == data[2][c]
                counts[family] = counts.get(family,0)+1
                if pattern not in global_patterns:
                    outside[family] = outside.get(family,0)+1
                # Align the two endpoint phases on each edge, then glue all exact exponents.
                x, modulus = 0, 1
                for d,(s,t),f in zip(pattern,pairs,fields):
                    k,_ = crt(targets(d,s,t)[1],2*s,targets(d,t,s)[1],2*t)
                    y = rotate(d,k,f)
                    x,modulus = crt(x,modulus,y,field_order(f))
                assert modulus == H and gcd(x,H)==1
                unit,_ = crt(x,H,1 % other,other)
                assert 0 < unit < M and gcd(unit,M)==1
                assert tuple(orbit(unit % field_order(f),f) for f in fields) == pattern
    phi = (p-1)*(q-1)*(r-1)
    for family in ("Gold","reciprocal Gold","Kasami","reciprocal Kasami"):
        assert counts[family] == phi and outside[family] == phi//2
    assert counts["inverse"]==1 and "inverse" not in outside
    assert sum(counts.values())==4*phi+1 and len(global_patterns)==2*phi+1
    print(f"n={n} fields={fields} compatible={sum(counts.values())} "
          f"global={len(global_patterns)} extra={sum(outside.values())} "
          f"actual_unit_lifts_verified={sum(counts.values())}",flush=True)


if __name__ == "__main__":
    for p,q,r in ((7,11,13),(7,11,17),(7,13,17)):
        tuples(p,q,r)
