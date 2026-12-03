"""Prove each indicated fixed k at all integer m,n >= k; see certificate.md."""
from fractions import Fraction
from hashlib import sha256
from math import comb, prod
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "queue"))
from wastlund41 import disk_polynomial


def normalize_cayley(k, m, n):
    """Return descending coefficients of H(z)=(1+z)^d P((z-1)/(z+1))."""
    p = disk_polynomial(k, m, n)
    d = len(p) - 1
    scale = Fraction(prod(k*(m-j)*(n-k+i)
                          for i in range(1,k+1) for j in range(i)), (m*n)**k)
    # p[r] multiplies (z-1)^r(z+1)^(d-r).
    basis = [[sum((-1)**(r-l)*comb(r,l)*comb(d-r, j-l)
                  for l in range(max(0,j-d+r),min(r,j)+1))
              for j in range(d, -1, -1)] for r in range(d+1)]
    values = [scale*sum(p[r]*basis[r][j] for r in range(d+1)) for j in range(d+1)]
    assert all(x.denominator == 1 for x in values)
    return [int(x) for x in values]


def differences(values):
    output = []
    while values:
        output.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return output


def extrapolate(values, length):
    """Recover integer values of degree <len(values) polynomials from initial nodes."""
    delta = differences(values)
    output = [delta[0]]
    for _ in range(length-1):
        for i in range(len(delta)-1):
            delta[i] += delta[i+1]
        output.append(delta[0])
    return output


def cayley_grid(k, length):
    d = k*(k-1)//2
    nodes = [[normalize_cayley(k,k+i,k+j) for j in range(d+1)] for i in range(d+1)]
    grids = []
    for index in range(d+1):
        rows = [extrapolate([p[index] for p in row], length) for row in nodes]
        grids.append(list(zip(*(extrapolate(list(col), length) for col in zip(*rows)))))
    for i,j in [(0,length-1),(length-1,0),(length-1,length-1)]:
        assert [g[i][j] for g in grids] == normalize_cayley(k,k+i,k+j)
    return grids


def minors(a):
    """Exact leading Hurwitz minors by fraction-free Routh condensation."""
    d = len(a)-1
    assert a[0] > 0
    rows = [a[::2],a[1::2]]
    delta = [1, rows[1][0]]
    for r in range(2, d+1):
        upper, lower = rows[-2:]
        width = max(len(upper), len(lower))
        upper += [0]*(width-len(upper))
        lower += [0]*(width-len(lower))
        denominator = delta[r-3] if r >= 3 else 1
        row = []
        for j in range(1, width):
            q, rem = divmod(lower[0]*upper[j] - upper[0]*lower[j], denominator)
            assert rem == 0
            row.append(q)
        rows.append(row)
        delta.append(row[0])
    return delta[1:]


def certify(k):
    d = k*(k-1)//2
    length = d*d+1
    grids = cayley_grid(k, length)
    # Include a0, whose bidegree is d, as an independent certificate.
    bounds = [d] + [r*d for r in range(1,d+1)]
    tables = [[[0]*(b+1) for _ in range(b+1)] for b in bounds]
    for i in range(length):
        for j in range(i+1):
            a = [g[i][j] for g in grids]
            assert all(a[r] == grids[r][j][i] for r in range(d+1))
            for bound,table,value in zip(bounds,tables,[a[0]]+minors(a)):
                if i <= bound:
                    table[i][j] = table[j][i] = value
    for r,table in enumerate(tables):
        rows = [differences(row) for row in table]
        mixed = [differences(list(col)) for col in zip(*rows)]
        flat = [v for row in mixed for v in row]
        assert min(flat) > 0, (k,r,min(flat))
        digest = sha256()
        for v in flat:
            # Self-delimiting nonnegative binary encoding, with a fixed endianness.
            data = v.to_bytes(max(1,(v.bit_length()+7)//8),'big')
            digest.update(len(data).to_bytes(4,'big')+data)
        label = 'leading' if r == 0 else f'Hurwitz {r}'
        print(f'k={k} {label:11s} bidegree<={len(table)-1:3d} '
              f'coefficients={len(flat):5d} positive={len(flat)} sha256={digest.hexdigest()}',
              flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs='+')
    args = parser.parse_args()
    for size in args.k:
        assert size >= 2
        certify(size)
