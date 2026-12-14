"""Independent exact sieve: prime-factor order reductions and normalized cosets."""
import json
import math
import sys

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
assert 5 <= LIMIT <= 1_000_000
spf = list(range(LIMIT + 2))
for p in range(2, math.isqrt(LIMIT + 1) + 1):
    if spf[p] == p:
        for n in range(p*p, LIMIT + 2, p):
            if spf[n] == n:
                spf[n] = p


def factors(n):
    ans = []
    while n > 1:
        p = spf[n]
        ans.append(p)
        while n % p == 0:
            n //= p
    return ans


def order(g, p):
    r = p - 1
    for l in factors(r):
        while r % l == 0 and pow(g, r // l, p) == 1:
            r //= l
    assert pow(g, r, p) == 1
    return r


def group(p, r):
    fs = factors(p - 1)
    g = next(g for g in range(2, p)
             if all(pow(g, (p-1)//l, p) != 1 for l in fs))
    root = pow(g, (p-1)//r, p)
    M = sorted(pow(root, i, p) for i in range(r))
    assert len(set(M)) == r and all(pow(u, r, p) == 1 for u in M)
    return M


result = dict(limit=LIMIT, fields=0, congruence=0, order2=0,
              fullOrbit=0, sidon=0, rows=[])
for p in range(3, LIMIT + 1, 2):
    if spf[p] != p:
        continue
    q = p
    candidates = []
    while q <= LIMIT:
        if q >= 5:
            result['fields'] += 1
            if q % 8 == 7:
                result['congruence'] += 1
                candidates.append(q)
        q *= p
    if not candidates:
        continue
    r2 = order(2, p)
    if r2*(r2-1) > p-1:
        continue
    for q in candidates:
        result['order2'] += 1
        gens = factors(q+1)
        r = math.lcm(*(order(g, p) for g in gens))
        if r*(r-1) > p-1:
            continue
        result['fullOrbit'] += 1
        M = group(p, r)
        assert all(g % p in M for g in gens)
        seen = {}
        witness = None
        for u in M:
            if u == 1:
                continue
            c = pow(u-1, r, p)
            if c in seen:
                v = seen[c]
                z = (u-1)*pow(v-1, -1, p) % p
                w = z*v % p
                assert z in M and w in M and u != v and z != 1
                assert (u-1) % p == (w-z) % p != 0
                witness = dict(a=u, b=1, c=w, d=z, difference=(u-1)%p)
                break
            seen[c] = u
        if witness is None:
            result['sidon'] += 1
        result['rows'].append(dict(q=q, p=p, r=r, gens=gens, witness=witness))
result['rows'].sort(key=lambda row: row['q'])
print(json.dumps(result, indent=2))
