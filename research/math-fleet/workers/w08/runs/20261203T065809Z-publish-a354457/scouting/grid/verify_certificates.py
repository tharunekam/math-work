from collections import defaultdict
from itertools import combinations
from math import isqrt
import json
from pathlib import Path


def is_square(x):
    return x >= 0 and isqrt(x) ** 2 == x


def verify_prime(grid, cert):
    coords = [(n, 1) for n in grid['signed_labels'][:-1]] + [(1, 0)]
    by_prime = defaultdict(list)
    for idx, p in cert['excluded_by_prime'].items():
        assert p > 2 and all(p % k for k in range(2, isqrt(p)+1))
        by_prime[p].append(grid['passing_partitions'][int(idx)])
    for p, groups in by_prime.items():
        qr = {k*k % p for k in range(1,p)}
        det = [[(x*v-y*u) % p for u,v in coords] for x,y in coords]
        assert all(det[i][j] for i,j in combinations(range(len(coords)),2))
        # Enumerate all pole residues directly; assign either unit character
        # to a denominator vanishing at the pole. Compare the characters of
        # all nonzero transformed differences, without row/column factorization.
        probes=[]
        for u,v in [(j,1) for j in range(p)]+[(1,0)]:
            denom=[(x*v-y*u) % p for x,y in coords]
            for unit in ((-1,1) if 0 in denom else (1,)):
                chars=[unit if r==0 else 1 if r in qr else -1 for r in denom]
                probes.append([[0 if r==0 else chars[i]*chars[j]*(1 if r in qr else -1) for j,r in enumerate(row)] for i,row in enumerate(det)])
        for left,right in groups:
            edges=[(i,j) for i in left for j in right if i!=j]
            i0,j0=edges[0]
            assert not any(all(M[i][j] == M[i0][j0] for i,j in edges[1:]) for M in probes)

def sample_controls():
    from fractions import Fraction
    from pole_candidates import det, normalize, candidates
    from pole_sieve import prime_obstructions
    # Test that a complete grid, moved by a rational Mӧbius map whose pole
    # can coincide with one of the input points mod p, passes the local sieve.
    a=(0,16594560,137675520,1202947200)
    b=(8928144,18974736,33489369,124634896,290566116,573506704)
    assert all(is_square(i+j) for i in a for j in b)
    signed=sorted(set(a)|{-j for j in b})
    L=[signed.index(i) for i in a];R=[signed.index(-j) for j in b]
    for p in (107,127,179,199):
        assert not prime_obstructions(signed+['infinity'],{0:(L,R)},p)
    # Re-evaluate cross-ratio positions of all generated finite poles on a
    # small independent sample, in exact rational arithmetic.
    x,y,z=(2,1),(7,1),(1,0)
    for i in range(-4,5):
        for j in range(1,5):
            t=Fraction(i,j)
            P=(2+5*t,1)
            assert normalize((P[0].numerator,P[0].denominator)) in candidates([x,y,z])

if __name__ == '__main__':
    a=json.loads(Path('projective-grids.json').read_text())
    b=json.loads(Path('projective-local-certificates.json').read_text())
    for grid,cert in zip(a,b):
        assert grid['id']==cert['id']; verify_prime(grid,cert)
    sample_controls()
    print('Independently verified',sum(len(v['excluded_by_prime']) for v in b),'modular obstruction certificates.')
