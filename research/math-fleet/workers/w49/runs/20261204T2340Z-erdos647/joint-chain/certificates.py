"""Exact factorization and recursive Lucas–Pocklington certificates."""
import math
import subprocess


def small_primes(limit):
    table = bytearray([1]) * (limit + 1)
    table[0:2] = b'\0\0'
    for d in range(2, math.isqrt(limit) + 1):
        if table[d]:
            table[d*d::d] = b'\0' * len(table[d*d::d])
    return [i for i, flag in enumerate(table) if flag]


def factorization(x):
    raw = subprocess.check_output(['factor', str(x)], text=True).split(':', 1)[1].split()
    factors = [int(item) for item in raw]
    assert all(p >= 2 for p in factors) and math.prod(factors) == x
    return {p: factors.count(p) for p in sorted(set(factors))}


class PrimeCertificates:
    def __init__(self):
        self.entries = {2: {'base': True}}

    def certify(self, p):
        if p in self.entries:
            return
        factors = factorization(p - 1)
        for q in factors:
            self.certify(q)
        bases = {}
        for q in factors:
            for a in range(2, p):
                if pow(a, p - 1, p) == 1 and math.gcd(pow(a, (p - 1)//q, p) - 1, p) == 1:
                    bases[q] = a
                    break
            else:
                raise ValueError(f'No Pocklington certificate for {p}')
        self.entries[p] = {'p_minus_one': factors, 'witness_by_prime': bases}


def evaluate(n, cert):
    rows = []
    # DivisorTail.uniform bounds τ(m)^6 by 139^6*m. Once this test succeeds,
    # all subsequent k have a larger threshold and a smaller predecessor.
    envelope = 139**6 * n
    for k in range(1, n):
        if (k+2)**6 >= envelope:
            break
        factors = factorization(n-k)
        for p in factors:
            cert.certify(p)
        tau = math.prod(v+1 for v in factors.values())
        rows.append({'k': k, 'factors': factors, 'tau': tau})
        if tau > k+2:
            return {'n': n, 'first_failure': k, 'tests': rows}
    return {'n': n, 'first_failure': None, 'tests': rows}


def read_powers(raw):
    powers = {int(p): e for p, e in raw.items()}
    assert all(p >= 2 and isinstance(e, int) and e > 0 for p, e in powers.items())
    return powers


def product(powers):
    return math.prod(p ** e for p, e in powers.items())


def check_primes(raw):
    entries = sorted((int(p), proof) for p, proof in raw.items())
    assert entries[0] == (2, {'base': True})
    proved = {2}
    for p, proof in entries[1:]:
        powers = read_powers(proof['p_minus_one'])
        witnesses = {int(q): int(a) for q, a in proof['witness_by_prime'].items()}
        assert p not in proved and product(powers) == p - 1
        assert set(witnesses) == set(powers) and set(powers) <= proved
        for q, a in witnesses.items():
            assert 1 < a < p and pow(a, p - 1, p) == 1
            assert math.gcd(pow(a, (p - 1) // q, p) - 1, p) == 1
        proved.add(p)
    return proved


