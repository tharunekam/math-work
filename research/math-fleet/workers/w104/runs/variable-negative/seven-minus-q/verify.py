"""Independently replay the six original power derivatives using tower arithmetic."""
import json
from pathlib import Path
P = Path(__file__).resolve().parent

def remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a

def arithmetic(m, low):
    q = 1 << m
    modulus = q | low
    def mul(a, b):
        acc = 0
        while b:
            if b & 1:
                acc ^= a
            a <<= 1
            if a & q:
                a ^= modulus
            b >>= 1
        return acc
    u = 2
    for i in range(1, m + 1):
        u = mul(u, u)
        if i <= m // 2:
            assert gcd(u ^ 2, modulus) == 1
    assert u == 2 and m % 2 == 1
    def tower(x, y):
        a, b = x % q, x // q
        c, d = y % q, y // q
        bd = mul(b, d)
        ac = mul(a, c)
        return (ac ^ bd) | ((mul(a ^ b, c ^ d) ^ ac) << m)
    def power(x, e):
        v = 1
        while e:
            if e & 1:
                v = tower(v, x)
            x = tower(x, x)
            e >>= 1
        return v
    return mul, power

def verify():
    rows = {}
    for line in (P / 'witnesses.txt').read_text().splitlines():
        m, low, rr, trial, *values = line.split()
        m, low, r = int(m), int(low), int(rr, 16)
        assert len(values) == 12 and m not in rows
        q = 1 << m
        mul, power = arithmetic(m, low)
        inputs = []
        cs = set()
        for j in range(0, 12, 4):
            c, b, a, t = (int(i, 16) for i in values[j:j+4])
            assert 1 < c < q and 0 <= b < q and 0 <= a < q and t == c ^ 1
            assert c not in cs
            cs.add(c)
            assert power(c,21) ^ power(c,7) ^ power(c,5) ^ mul(c,mul(r,r)^r^1) ^ 1 == 0
            assert mul(c,mul(b,b)^b) == power(t,8)
            assert mul(c,b) == mul(a,a)^mul(a,t)^mul(t,t)
            inputs.append(a | (t << m))
        rows[m] = (low, r | q, inputs)
    for line in (P/'small.txt').read_text().splitlines():
        m, low, y, *xs = map(int, line.split())
        assert m in (7,9,11) and m not in rows
        rows[m] = low, y, xs
    assert set(rows) == set(range(7,92,2))
    for m, (low, y, xs) in sorted(rows.items()):
        q = 1 << m
        _, power = arithmetic(m, low)
        e = q*q-1+7-q
        points = {z for x in xs for z in (x,x^1)}
        assert len(points) == 6 and all(0 <= z < q*q for z in points)
        assert all(power(z,e)^power(z^1,e) == y for z in points)
    delta = (21*8)**3
    assert (1<<89) >= delta**4
    print(json.dumps(dict(odd_half_degrees=sorted(rows),direct_original_inputs=6*len(rows),degree_bound=delta,prime_descent_half_degree=23,eventual_from_half_degree=89), indent=2))

if __name__ == '__main__':
    verify()
