#!/usr/bin/env python3
"""Compare the two one-block tilted-window tests with exact prime-field Bose gaps."""

import argparse
import json
from collections import Counter
from math import isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def prime_factors(n):
    ds = []
    i = 2
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            while n % i == 0:
                n //= i
        i += 1
    return ds + ([n] if n > 1 else [])


class Quadratic:
    def __init__(self, p, t, n):
        self.p, self.t, self.n = p, t, n
        self.one, self.x = (1, 0), (0, 1)

    def add(self, a, b):
        return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)

    def sub(self, a, b):
        return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)

    def mul(self, a, b):
        v = a[1] * b[1]
        return ((a[0] * b[0] - self.n * v) % self.p,
                (a[0] * b[1] + a[1] * b[0] + self.t * v) % self.p)

    def power(self, a, k):
        v = self.one
        while k:
            if k % 2:
                v = self.mul(v, a)
            a = self.mul(a, a)
            k //= 2
        return v

    def inv(self, a):
        n = (a[0] * a[0] + self.t * a[0] * a[1] + self.n * a[1] * a[1]) % self.p
        c = pow(n, -1, self.p)
        return ((a[0] + self.t * a[1]) * c % self.p, -a[1] * c % self.p)


def two_omissions(E):
    p, x, one = E.p, E.x, E.one
    Q, L = p + 1, 2 * p
    w = E.power(x, p - 1)
    xi = E.inv(x)
    a, b = E.inv(E.power(w, 2)), E.inv(w)
    A, B = E.power(xi, Q-2), E.power(xi, Q-1)
    D = E.inv(E.sub(a, b))
    H = E.mul((2 % p, 0), E.mul(E.mul(A, B), E.mul(D, D)))
    xQ = E.power(xi, Q)
    k = E.mul(E.add(one, xQ), D)
    W, X = one, one
    for _ in range(Q-2):
        U, V = E.inv(E.sub(W, a)), E.inv(E.sub(W, b))
        h1 = E.mul(E.mul(E.mul(xQ, X), X), E.mul(U, V))
        h2 = E.mul(E.mul(k, X), E.sub(E.mul(B, V), E.mul(A, U)))
        H = E.add(H, E.add(h1, h2))
        W, X = E.mul(W, w), E.mul(X, xi)
    total = E.sub((p-1, 0), E.mul(E.power(x, L*(L-1)//2), H))
    assert total[1] == 0
    return total[0]


def fast_tests(p, t, n, E):
    D, L = 2*p + 3, 2*p - 1
    U = [1, pow(n, -2, p)]
    while len(U) <= D:
        U.append((t * U[-1] - n * U[-2]) % p)
    A = [(1-u) % p for u in U]
    assert A[D] == 0
    if 0 in A[1:D]:
        return True, True, None, None
    value = 1
    for a in A[1:L+1]:
        value = value * a % p
    block, block_next = value, value * A[L+1] % p
    for j in range(1, 4):
        value = value * A[j+L] * pow(A[j], -1, p) % p
        block = (block + value) % p
        block_next = (block_next + value * A[j+L+1]) % p
    G = (t**3 - 5*n*t + n + n*n) % p
    S = -G * pow((t*t-4*n)*t, -1, p) % p
    Snext = two_omissions(E)
    return block != S, block == 0 or (S*block_next - Snext*block) % p != 0, S, Snext


def reference(p, t, n):
    M, L = p*p-1, 2*p-1
    # Tr(x^j) has first two terms 2,t and the same trace-norm recurrence.
    T = [2 % p, t]
    while len(T) < M:
        T.append((t*T[-1] - n*T[-2]) % p)
    F = [(1-y) % p for y in T]
    marks = [i for i, y in enumerate(F) if not y]
    assert len(marks) == p
    gap = max((marks[(i+1) % p]-h) % M - 1 for i, h in enumerate(marks))
    value, zeros = 1, 0
    for f in F[:L]:
        value, zeros = value * (f or 1) % p, zeros + (f == 0)
    S, Snext = 0, 0
    inverses = [1, *[pow(i, -1, p) for i in range(1, p)]]
    for j, a in enumerate(F):
        b = F[(j+L) % M]
        w = 0 if zeros else value
        S, Snext = (S + w) % p, (Snext + w*b) % p
        value = value * inverses[a] * (b or 1) % p
        zeros += (b == 0) - (a == 0)
    return gap, S, Snext


def run(limit):
    counts = Counter()
    examples = {}
    fields = 0
    field_misses = []
    for p in range(5, limit + 1):
        if not prime(p):
            continue
        fields += 1
        M = p*p-1
        factors = prime_factors(M)
        good = 0
        for t in range(1, p):
            for n in range(1, p):
                if (n*t*t-n*n-n-t) % p or (t**3-5*n*t+n+n*n) % p == 0:
                    continue
                if pow((t*t-4*n) % p, (p-1)//2, p) != p-1:
                    continue
                E = Quadratic(p, t, n)
                if any(E.power(E.x, M//l) == E.one for l in factors):
                    continue
                assert E.power(E.x, M) == E.one
                good += 1
                a, b, S, Snext = fast_tests(p, t, n, E)
                gap, true_S, true_next = reference(p, t, n)
                if S is not None:
                    assert (S, Snext) == (true_S, true_next)
                assert gap >= 2*p+2
                if a or b:
                    assert gap >= 2*p+3
                if S is None:
                    kind = 'endpoint interior'
                elif a and b:
                    kind = 'both moments'
                elif a:
                    kind = 'zeroth only'
                elif b:
                    kind = 'ratio only'
                elif gap == 2*p+2:
                    kind = 'exact four-site gap'
                else:
                    kind = 'both tests inconclusive'
                counts[kind] += 1
                examples.setdefault(kind, [p,t,n,gap])
        if not good:
            field_misses.append(p)
    return {'prime_limit':limit,'prime_fields':fields,'nonexceptional_conjugate_pairs':sum(counts.values()),
            'classes':dict(counts),'first_examples_q_t_n_gap':examples,'no_quartic_pair':field_misses}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=127)
    print(json.dumps(run(parser.parse_args().limit), indent=2, sort_keys=True))
