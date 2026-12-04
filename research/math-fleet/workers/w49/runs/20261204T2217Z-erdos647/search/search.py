"""Scan a specified fresh progression with necessary divisor obstructions."""
import argparse
import json
import math
import subprocess
import time
from pathlib import Path

import numpy as np

A = 178097715235440  # 720720 times 17*19*23*29*31*37
SHIFTS = (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24)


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
    assert math.prod(factors) == x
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


def run(root, lower, count, chunk, cutoff, A):
    t0 = (lower + A - 1) // A
    excluded_below = 1000000000000000000000000
    last = A*(t0+count-1)
    assert last < excluded_below or A*t0 >= excluded_below + 392979441335480
    ps = [p for p in small_primes(cutoff) if A % p]
    for k in SHIFTS:
        tau = sum(k%d==0 for d in range(1,k+1))
        assert A%k==0 and 4*tau>k+2 and (k*ps[-1])**2 < A*t0-k
    rules = [(p, [(k * pow(A, -1, p)) % p for k in SHIFTS]) for p in ps]
    cert = PrimeCertificates()
    survivors = []
    chunks = []
    start = time.monotonic()
    for size0 in range(0, count, chunk):
        start_t = t0 + size0
        length = min(chunk, count-size0)
        alive = np.ones(length, dtype=np.bool_)
        for p, residues in rules:
            s = start_t % p
            for r in residues:
                alive[(r-s)%p::p] = False
        hits = np.flatnonzero(alive)
        for idx in hits:
            survivors.append(evaluate(A*(start_t+int(idx)), cert))
        chunks.append({'t_start': start_t, 'length': length, 'survivors': len(hits)})
        if len(chunks)%8==0:
            print('checked',min(size0+chunk,count),'survivors',len(survivors),'seconds',round(time.monotonic()-start,1),flush=True)
    outcome={'start_t':t0, 'count':count, 'start_n':A*t0, 'end_n':last, 'A':A, 'sieve_shifts':SHIFTS,
             'sieve_prime_bound':cutoff, 'sieve_prime_count':len(ps), 'chunk_counts':chunks, 'survivors':survivors,
             'prime_certificates':cert.entries}
    root.write_text(json.dumps(outcome,indent=2)+'\n')
    print('full witness count',sum(x['first_failure'] is None for x in survivors),'survivors',len(survivors),'elapsed',round(time.monotonic()-start,1),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--lower',type=int,default=2*10**22)
    parser.add_argument('--count',type=int,default=2**26)
    parser.add_argument('--chunk',type=int,default=2**20)
    parser.add_argument('--cutoff',type=int,default=25000)
    parser.add_argument('--multiplier', type=int, default=A)
    options=parser.parse_args()
    run(options.output, options.lower, options.count, options.chunk, options.cutoff, options.multiplier)
