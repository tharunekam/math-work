"""Verify a prescribed quartic leave excluded by a modular eigenspace.

For each k >= 10 congruent to 4 mod 6, let N = k(k-1)+5 and m=N-24.
The leave is X disjoint union Y disjoint union Circ(m; +/-1,+/-2).
The four-regular graphs X and Y below share their rational characteristic
polynomial. Indeed D=diag(J6-3I6,3I6) satisfies DX=YD and D^2=9I.
This is an instance of Godsil and McKay, Constructing cospectral graphs,
Aequationes Mathematicae 25 (1982), 257-268. The matrix identity is
checked directly below.

On the rational sum-zero subspace H, the characteristic polynomial of
the leave adjacency L is a square. The spectrum of the circulant pairs
frequencies j and -j, with just the constant frequency unpaired since
m is odd. Removing its factor x-4 from the full characteristic
polynomial gives a monic square over Q (indeed over Z). X and Y
contribute identical factors. This establishes the rational
multiplicity and determinant tests, with no trace assertion.

In characteristic 3, X-I and Y-I have nullities 2 and 3. Each m is odd
and prime to 3. Cyclic translation is diagonalizable over an algebraic
closure, since T^m-1 has distinct roots. Inversion again pairs all
nonconstant frequencies. The constant eigenvalue 4 is 1 mod 3, so the
circulant's 1-eigenspace has odd dimension. Also 3 does not divide N,
so the full space splits as H plus the constant line. Removing one
constant dimension leaves an odd-dimensional 1-eigenspace in H.

If L came from a simple k-regular C4-free graph with adjacency A, the
common-neighbor identity would give A^2=(k-1)I+J-L. Regularity implies
AJ=JA, hence AL=LA. A preserves the above eigenspace, where A^2=2I
over F3. A vector space admitting this action is a vector space over
F3[t]/(t^2-2), and its F3 dimension must be even. This excludes the
specified leave for every such k. Other quartic leaves remain possible.

Running this script checks the first parameter k=10 with exact integer
matrix arithmetic, independently of any graph enumeration or CAS.
"""
from itertools import combinations
from math import isqrt
import json


def identity(size):
    return [[int(i == j) for j in range(size)] for i in range(size)]


def product(left, right):
    columns = list(zip(*right))
    return [[sum(a*b for a, b in zip(row, col)) for col in columns] for row in left]


def components():
    cross = ["101100", "001101", "010101", "110010", "001011", "110010"]
    match = [(0, 1), (2, 4), (3, 5), (6, 9), (7, 10), (8, 11)]
    pairs = []
    for switch in (0, 1):
        mat = [[0]*12 for _ in range(12)]
        for i, j in match:
            mat[i][j] = mat[j][i] = 1
        for i, row in enumerate(cross):
            for j, val in enumerate(row):
                mat[i][j+6] = mat[j+6][i] = int(val) ^ switch
        assert all(sum(row) == 4 for row in mat)
        pairs.append(mat)
    return pairs


def circulant(size):
    return [[int((i-j) % size in {1, 2, size-1, size-2}) for j in range(size)]
            for i in range(size)]


def direct_sum(blocks):
    n = sum(map(len, blocks))
    out = [[0]*n for _ in range(n)]
    start = 0
    for block in blocks:
        for i, row in enumerate(block):
            out[start+i][start:start+len(row)] = row
        start += len(block)
    return out


def rank_mod(matrix, prime):
    mat = [[x % prime for x in row] for row in matrix]
    used = 0
    for j in range(len(mat[0])):
        pivot = next((i for i in range(used, len(mat)) if mat[i][j]), None)
        if pivot is None:
            continue
        mat[used], mat[pivot] = mat[pivot], mat[used]
        scale = pow(mat[used][j], -1, prime)
        for i in range(used+1, len(mat)):
            factor = mat[i][j]*scale % prime
            if factor:
                mat[i] = [(x-factor*y) % prime for x, y in zip(mat[i], mat[used])]
        used += 1
    return used


def nullity_at_one(mat):
    reduced = [[v - int(i == j) for j, v in enumerate(row)]
               for i, row in enumerate(mat)]
    return len(mat) - rank_mod(reduced, 3)


def determinant(matrix):
    mat = [row.copy() for row in matrix]
    previous, sign = 1, 1
    for i in range(len(mat)-1):
        if mat[i][i] == 0:
            row = next((j for j in range(i+1, len(mat)) if mat[j][i]), None)
            if row is None:
                return 0
            mat[i], mat[row] = mat[row], mat[i]
            sign *= -1
        pivot = mat[i][i]
        for j in range(i+1, len(mat)):
            for h in range(i+1, len(mat)):
                val = pivot*mat[j][h] - mat[j][i]*mat[i][h]
                assert val % previous == 0
                mat[j][h] = val // previous
        previous = pivot
    return sign*mat[-1][-1]


def verify():
    k = 10
    n = k*(k-1)+5
    x, y = components()
    d = [[(1-3*int(i == j)) if i < 6 and j < 6 else 3*int(i == j)
          for j in range(12)] for i in range(12)]
    assert product(d, d) == [[9*z for z in row] for row in identity(12)]
    assert product(d, x) == product(y, d)
    z = circulant(n-24)
    leave = direct_sum([x,y,z])
    assert all(sum(row) == 4 for row in leave)
    assert all(leave[i][i] == 0 for i in range(n))
    assert all(leave[i][j] == leave[j][i] for i,j in combinations(range(n),2))
    h = [[leave[i][j] - leave[i][-1] for j in range(n-1)] for i in range(n-1)]
    component_nullities = [nullity_at_one(mat) for mat in (x,y,z)]
    hnull = nullity_at_one(h)
    assert component_nullities == [2,3,1] and hnull == 5
    hom = [[(k-1)*int(i == j)-v for j,v in enumerate(row)] for i,row in enumerate(h)]
    det = determinant(hom)
    assert det > 0 and isqrt(det)**2 == det
    return {"degree":k, "order":n, "leave_degree":4, "modulus":3, "eigenvalue":1,
            "component_nullities":component_nullities, "zero_sum_nullity":hnull,
            "square_determinant_root":str(isqrt(det)),
            "forbidden_square_scalar":(k-2)%3}


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
