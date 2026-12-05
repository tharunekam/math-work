"""Exact loss and edge counts for nonlinear cubic-subfield cap deletions."""
from array import array
import json


def field(q, poly):
    def raw(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return z
    for generator in range(2, q):
        exp = [1]
        for _ in range(q - 2):
            exp.append(raw(exp[-1], generator))
        if len(set(exp)) == q - 1 and 0 not in exp and raw(exp[-1], generator) == 1:
            break
    else:
        raise AssertionError('no primitive element; polynomial not certified')
    log = [0] * q
    for i, x in enumerate(exp):
        log[x] = i
    exp *= 2
    def mul(a, b):
        return exp[log[a] + log[b]] if a and b else 0
    def inv(a):
        assert a
        return exp[q - 1 - log[a]]
    return mul, inv, generator


def check(s, poly):
    q = s**3
    mul, inv, gen = field(q, poly)
    F = [x for x in range(q) if (not x or mul(x, inv(x)) == 1) and
         (not x or all(mul(x, y) in range(q) for y in (0, 1)))]
    # The cyclic multiplicative subgroup of order s-1, together with zero.
    def power(x, n):
        z = 1
        while n:
            if n & 1:
                z = mul(z, x)
            x = mul(x, x)
            n >>= 1
        return z
    S = [x for x in F if power(x, s) == x]
    assert len(S) == s and all(x ^ y in S and mul(x, y) in S for x in S for y in S)
    alpha = next(x for x in F if x not in S)
    a2 = mul(alpha, alpha)
    assert len({x ^ mul(y, alpha) ^ mul(z, a2) for x in S for y in S for z in S}) == q
    T = [(t, mul(t, t)) for t in S[:-1]]
    # Check the cap property by checking every triple for noncollinearity.
    triples = 0
    for i, (a, b) in enumerate(T):
        for j in range(i):
            c, d = T[j]
            for k in range(j):
                e, f = T[k]
                assert mul(a ^ c, b ^ f) != mul(a ^ e, b ^ d)
                triples += 1
    slopes = {mul(t, alpha) ^ mul(t2, a2) ^ z for t, t2 in T for z in S}
    assert len(slopes) == s * (s - 1)
    B = {(0, b) for b in S if b}
    B |= {(a, mul(a, z)) for a in S if a for z in slopes}
    R = slopes | {q}  # q encodes the vertical direction
    w = len(B)
    extra = q + 1 - w - len(R)
    A = R | set([z for z in range(q + 1) if z not in R][:extra])
    assert w == (s - 1) * (s*s - s + 1)
    assert extra == s*s - s + 1
    assert len(A) + w + 1 == q + 2
    # Count every affine incidence from B, independently of the cap proof.
    cnt = array('H', [0]) * (q*q)
    for a, b in B:
        if a:
            ai = inv(a)
            for x in range(q):
                y = mul(ai, 1 ^ mul(b, x))
                cnt[x*q + y] += 1
        else:
            x = inv(b)
            for y in range(q):
                cnt[x*q + y] += 1
    internal_twice = sum(cnt[a*q+b] for a,b in B)
    assert internal_twice == s*(s-1)*(s*s-1)
    assert all(cnt[a*q+b] == (s if a else s*(s-1)) for a,b in B)
    ids = {a*q+b for a,b in B}
    hist = {}
    outside_B_max = 0
    sumdeg = 0
    unsafe_rays = set()
    for a in range(q):
        ai = inv(a) if a else 0
        for b in range(q):
            i = a*q+b
            if not i or i in ids:
                continue
            loss = cnt[i]
            outside_B_max = max(outside_B_max, loss)
            assert loss <= 2
            ray = mul(b, ai) if a else q
            if loss == 2:
                unsafe_rays.add(ray)
            if ray in R:
                assert loss <= 1
            deg = q+1-loss-(ray in A)
            assert deg >= q-2
            hist[deg] = hist.get(deg, 0)+1
            sumdeg += deg
    safe_extra_rays = len(set(range(q+1)) - R - unsafe_rays)
    if s >= 8:
        assert safe_extra_rays == s < extra
    abs_retained = q+1-len(A)
    hist[q-1] = hist.get(q-1, 0)+abs_retained
    sumdeg += abs_retained*(q-1)
    N = q*q-1
    assert sum(hist.values()) == N and sumdeg % 2 == 0
    surplus = sumdeg//2-q*N//2
    assert surplus == internal_twice//2-w == (s-1)*(s*(s-1)**2//2-1)
    return dict(s=s,q=q,primitive=gen,cap_size=len(T),cap_triples=triples,deleted_affine=w,
                deleted_absolute=len(A),extra_absolute=extra,affine_incidences=w*q,
                safe_extra_rays_at_loss_one=safe_extra_rays,
                internal_edges=internal_twice//2,retained_vertices=N,
                max_retained_affine_B_neighbors=outside_B_max,
                min_degree=min(hist),degree_histogram=hist,edges=sumdeg//2,surplus=surplus)


if __name__ == '__main__':
    print(json.dumps([check(4,0x43),check(8,0x211),check(16,0x1053)],sort_keys=True,indent=2))
