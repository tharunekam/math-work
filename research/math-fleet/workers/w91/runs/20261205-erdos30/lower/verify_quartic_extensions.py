"""Verify all residual extension-field certificates with integer polynomial arithmetic.

Usage: python verify_quartic_extensions.py quartic-residual-extensions.json quartic-extension-certificates.json
"""
import hashlib
import json
import sys


def prime_factors(n):
    ans = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ans.append(n)
    return ans


def power(a, exponent, mul, one):
    value = one
    while exponent:
        if exponent % 2:
            value = mul(value, a)
        exponent //= 2
        if exponent:
            a = mul(a, a)
    return value


def has_order(a, n, ps, mul, one):
    return power(a,n,mul,one) == one and all(power(a,n//r,mul,one) != one for r in ps)


def verify(row):
    p,k,q = (row[key] for key in ('p','k','q'))
    assert prime_factors(p) == [p] and k >= 2 and q == p**k
    modulus = row['x_to_k']
    assert len(modulus) == k and all(type(v) is int and 0 <= v < p for v in modulus)

    def digits(a):
        assert type(a) is int and 0 <= a < q
        return tuple((a//p**j)%p for j in range(k))

    zero,one,z = digits(0),digits(1),digits(p)

    def add(a,b):
        return tuple((x+y)%p for x,y in zip(a,b))

    def sub(a,b):
        return tuple((x-y)%p for x,y in zip(a,b))

    def mul(a,b):
        v = [0]*(2*k-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                v[i+j] += x*y
        for d in range(2*k-2,k-1,-1):
            for j,x in enumerate(modulus):
                v[d-k+j] += v[d]*x
        return tuple(x%p for x in v[:k])

    # An element of multiplicative order q−1 in this q-element quotient
    # ring has q−1 distinct nonzero powers, so all nonzero elements are units.
    assert has_order(z,q-1,prime_factors(q-1),mul,one)
    t,n = digits(row['t']),digits(row['n'])

    def times(v,w):
        a,b = v
        c,d = w
        prod = mul(b,d)
        return sub(mul(a,c),mul(n,prod)),add(add(mul(a,d),mul(b,c)),mul(t,prod))

    elem,unit=(zero,one),(one,zero)
    M=q*q-1
    factors=sorted(set(prime_factors(q-1)+prime_factors(q+1)))
    assert has_order(elem,M,factors,times,unit)

    if row['method'] == 'quartic':
        t2,n2=mul(t,t),mul(n,n)
        assert sub(sub(sub(mul(n,t2),n2),n),t) == zero
        assert add(sub(mul(t,t2),mul(digits(5%p),mul(t,n))),add(n,n2)) != zero
    else:
        assert row['method'] == 'explicit-empty-arc'
        phase = row['phase']
        assert 0 <= phase < M
        v = power(elem,phase,times,unit)
        for _ in range(2*q+2):
            assert v[1] != one
            v = times(v,elem)


def check(rows,certificates):
    assert rows == [[r['q'],r['p'],r['k']] for r in certificates]
    assert len({r[0] for r in rows}) == len(rows)
    digest=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
    assert digest == 'c004bbeea17d0c857024dea32751a2a1176d33fb1ba86c19dbb42d893c84ee3f'
    for row in certificates:
        verify(row)
    archive=hashlib.sha256(json.dumps(certificates,separators=(',',':')).encode()).hexdigest()
    return {'verified':len(rows),'quartic':sum(r['method']=='quartic' for r in certificates),
            'explicit_empty_arcs':[r['q'] for r in certificates if r['method']=='explicit-empty-arc'],
            'largest':max(r['q'] for r in certificates),'residual_input_sha256':digest,
            'compact_certificates_sha256':archive}


if __name__ == '__main__':
    with open(sys.argv[1]) as f: rows = json.load(f)
    with open(sys.argv[2]) as f: certificates = json.load(f)
    print(json.dumps(check(rows,certificates),indent=2))
