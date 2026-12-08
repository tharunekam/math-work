"""Verify a certificate directly, without importing the generator or replaying its search."""
import json
import sys
from math import isqrt, prod


def verify(path):
    c = json.load(open(path, encoding='utf-8'))
    a, b = c['shape']
    assert (a, b) in [(1,1), (4,1), (1,4)]
    assert c['b'] >= 0 and c['d'] >= 0
    T = a*9**c['b'] + b*25**c['d']
    assert T == int(c['target'])
    x, y = int(c['x_hex'],16), int(c['y_hex'],16)
    n = T + x*x + y*y
    assert x >= 0 and y >= 0 and n%8 == 7 and n.bit_length() == c['n_bits']
    primes = c['primes']
    assert len(set(primes)) == len(primes)
    for p in primes:
        assert p>=3 and p%4 == 3 and all(p%d for d in range(2,isqrt(p)+1))
    # Independent enumeration: all restricted squares, including every dyadic
    # exponent that can fit before T. Filter their sum by free-square parity.
    def terms(base):
        v = 1
        pool = set()
        while v < T:
            w = v
            while w < T:
                pool.add(w)
                w *= 4
            v *= base
        return pool
    square_sums = {(i*i+j*j)%8 for i in range(8) for j in range(8)}
    left = [s for s in terms(9) if s%8 in (1,4)]
    right = [s for s in terms(25) if s%8 in (1,4)]
    assert all((7-(s+t))%8 not in square_sums for s in [0] for t in (0,1,4))
    smaller = {s+t for s in left for t in right if s+t<T and (n-s-t)%8 in square_sums}
    assert len(smaller) == c['smaller_offsets']
    if c["strategy"] == "distinct":
        m = len(smaller)
        assert len(primes) == m
        assert all(p > m and (T-s)%p != 0 for p,s in zip(primes,sorted(smaller)))
        assert all((n-s)%p == 0 and (n-s)%(p*p) != 0 for p,s in zip(primes,sorted(smaller)))
        assert 0 <= int(c["lift_multiplier_hex"],16) <= m
        assert n <= T + 2*(8*prod(primes)*(m+1))**2
    counts = []
    for p in primes:
        # n remains in this class mod p^2 if x increases by 2 prod(p^2).
        r = n % (p*p)
        blocked = {s for s in smaller if s%p == r%p and s%(p*p) != r}
        counts.append(len(blocked))
        smaller -= blocked
    assert not smaller, 'unblocked offsets: '+str(sorted(smaller)[:10])
    # The generator may assign overlapping candidates differently on its final
    # lift. Its declared counts record that construction, not these greedy counts.
    assert sum(c['assigned_counts']) == sum(counts)
    period = 2 * prod(p*p for p in primes)
    assert ((x+period)**2 - x*x)%8 == 0
    print(f'{path}: {c["smaller_offsets"]} smaller offsets, {len(primes)} prime classes, n has {n.bit_length()} bits')


if __name__ == '__main__':
    for path in sys.argv[1:]:
        verify(path)
