"""Find all k>1 with k-1 and k+1 supported on the supplied primes."""
import argparse
import itertools
import json
from math import isqrt, prod


def smooth(n, primes):
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def fundamental(d):
    root = isqrt(d)
    offset, denominator, quotient = 0, 1, root
    old_x, x = 0, 1
    old_y, y = 1, 0
    while True:
        old_x, x = x, quotient*x + old_x
        old_y, y = y, quotient*y + old_y
        if x*x - d*y*y == 1:
            return x, y
        offset = denominator*quotient - offset
        denominator = (d - offset*offset) // denominator
        quotient = (root + offset) // denominator



def pell_rows(primes):
    answers = set()
    for count in range(1, len(primes)+1):
        for subset in itertools.combinations(primes, count):
            d = prod(subset)
            a, b = fundamental(d)
            if not smooth(b, primes):
                continue
            def advance(x, y):
                return a*x + d*b*y, b*x + a*y
            bound = 1
            for p in primes:
                x, y = a, b
                while y % p:
                    x, y = advance(x, y)
                while y % p == 0:
                    y //= p
                    bound *= p
            x, y, n = a, b, 1
            while y <= bound*n:
                if smooth(y, primes):
                    answers.add(x)
                x, y = advance(x, y)
                n += 1
    return sorted(answers)


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def polynomial_gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


class Field:
    def __init__(self, m, modulus):
        self.m = m
        self.modulus = modulus
        assert modulus.bit_length() == m+1
        assert is_prime(m)
        value = 2
        for i in range(m):
            value = self.multiply(value, value)
        assert value == 2 and polynomial_gcd(6, modulus) == 1

    def multiply(self, a, b):
        product = 0
        while b:
            if b & 1:
                product ^= a
            a <<= 1
            b >>= 1
        return remainder(product, self.modulus)

    def power(self, a, exponent):
        assert 0 <= a < 2**self.m
        result = 1
        while exponent:
            if exponent & 1:
                result = self.multiply(result, a)
            exponent >>= 1
            a = self.multiply(a, a)
        return result


def is_prime(n):
    return n >= 2 and all(n % i != 0 for i in range(2, isqrt(n)+1))


def verify(data):
    g, finite = data['gap'], data['residuals']
    seeds = (2**g+3, 2**(g+1)+3)
    denoms = data['exceptional_primes']
    assert list(sorted(set(denoms))) == denoms and all(map(is_prime, denoms))
    assert smooth(2*g*(g-1)*(g+1), denoms)
    # Sieve every prime below each explicit Hasse threshold using integers.
    required = set()
    for d in seeds:
        p = 2
        while 2**p < (2*(d-3)**2*(d-5)+9)**2:
            if is_prime(p) and p not in denoms:
                required.add((p, d))
            p += 1
    recorded = {(r['degree'], r['d']) for r in data['seed_rows']}
    assert required == recorded and len(recorded) == len(data['seed_rows'])
    xs = pell_rows(denoms)
    assert xs == data['pell_indices']
    expected = {('upper', x) for x in [1, *xs]}
    expected.update(('lower', x) for x in xs if x > g)
    assert len(expected) == len(finite)
    fields = {}
    for row in [*data['seed_rows'], *finite]:
        m = row['degree']
        modulus = int(row['modulus'])
        if (m, modulus) not in fields:
            fields[m, modulus] = Field(m, modulus)
        F = fields[m, modulus]
        order = 2**m-1
        if 'kind' in row:
            kind, index = row['kind'], row['index']
            expected.remove((kind, index))
            assert g % m and (index if kind == 'upper' else index-g) % m
            residue = pow(2,index,order)
            d = 1+(1+2**g)*residue if kind == 'upper' else 1+2**g+residue
            d = 1+(d-1)%order
            assert d == row['reduced_exponent']
        else:
            d = row['d']
        pts = {int(v)^bit for v in row['representatives'] for bit in (0,1)}
        assert len(pts) == 6
        for z in pts:
            assert F.power(z,d)^F.power(z^1,d) == int(row['output'])
            derivative = 1+(d-2)%order
            assert F.power(z,derivative) != F.power(z^1,derivative)
    assert not expected
    return {'gap':g, 'exceptional_primes':denoms, 'squarefree_radicands':2**len(denoms)-1,
            'pell_indices':len(xs), 'largest_index':xs[-1], 'seed_certificates':len(recorded),
            'residual_certificates':len(finite), 'physical_input_checks':6*(len(finite)+len(recorded))}


if __name__ == '__main__':
    import pathlib
    import sys
    for name in sys.argv[1:]:
        data = json.loads(pathlib.Path(name).read_text())
        print(json.dumps(verify(data)))
