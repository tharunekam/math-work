"""Exclude the seven connected cubic leaves on 16 vertices left by the spectral tests.

For a simple 4-regular C4-free host with prescribed leave L, the symmetric
adjacency A would have zero diagonal and square M=3I+J-L. The test below
asks less: could M be the square of any symmetric mod-4 matrix with even
diagonal? No host graphs are generated.

Let R be the reduction of such a root modulo 2. It is alternating, R^2=M
mod 2, and its row parities equal diag(M mod 2)=0. R commutes with M.
Every RM^j is alternating, since R^(2j+1)=(R^j)^t R R^j. These are
linear conditions on the independent upper-triangle entries. Enumerate
the resulting linear space, testing R^2=M by the exact quadratic expansion
for sums of basis matrices. For a symmetric lift S, (S^2)_ii is the sum
of the squares of the entries in row i. Modulo 4 this equals the number
of odd entries, hence the weight of row i of R. Every weight must be
0 modulo 4. Testing this necessary condition excludes the remaining roots.

Usage: python cubic16_mod4.py. Python standard library only.
"""
from itertools import combinations
import json

SURVIVORS = (
    "O???C@_[B_R?aGB_?w?M?",
    "O??CA?_cf?HG?wHGB_?w?",
    "O??CA?oID@P_Q_D_AIAI?",
    "O??CA?oI@P@ad?T?OWAE?",
    "O??CA?oBE@T?X??sBO?i?",
    "O?AA@?OaE?h_M?Go?k?d?",
    "O?AA@?O`ECK_CcEODC?R?",
)


def graph6(code):
    n = ord(code[0])-63
    bits = [(ord(c)-63) >> j & 1 for c in code[1:] for j in reversed(range(6))]
    rows = [0]*n
    for (j,i), bit in zip(((j,i) for j in range(n) for i in range(j)), bits):
        if bit:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return rows


def xor_rows(mask, rows):
    ans = 0
    while mask:
        bit = mask & -mask
        ans ^= rows[bit.bit_length()-1]
        mask ^= bit
    return ans


def times(left, right):
    return [xor_rows(row, right) for row in left]


def matrix_code(rows):
    return sum(row << (i*len(rows)) for i,row in enumerate(rows))


def linear_system(target):
    n = len(target)
    edges = list(combinations(range(n), 2))
    slots = {(i,j):1 << q for q,(i,j) in enumerate(edges)}

    def slot(i,j):
        return slots.get((min(i,j),max(i,j)), 0)

    equations = [sum(slot(i,j) for j in range(n)) for i in range(n)]
    for i,j in edges:
        equation = 0
        for h in range(n):
            if target[j] >> h & 1:
                equation ^= slot(i,h)
            if target[i] >> h & 1:
                equation ^= slot(j,h)
        equations.append(equation)
    power = target
    for _ in range(n):
        for i in range(n):
            equations.append(sum(slot(i,j) for j in range(n) if power[i] >> j & 1))
        power = times(power,target)

    pivots = {}
    for equation in equations:
        while equation:
            pivot = equation.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = equation
                break
            equation ^= pivots[pivot]

    basis = []
    for free in sorted(set(range(len(edges))) - set(pivots)):
        assignment = 1 << free
        for pivot, row in sorted(pivots.items()):
            if (row & assignment).bit_count() % 2:
                assignment |= 1 << pivot
        assert all((row & assignment).bit_count() % 2 == 0 for row in equations)
        mat = [0]*n
        for t,(i,j) in enumerate(edges):
            if assignment >> t & 1:
                mat[i] |= 1 << j
                mat[j] |= 1 << i
        basis.append(mat)
    return basis


def linear_values(coeffs):
    values = [0]
    for coeff in coeffs:
        values += [v ^ coeff for v in values]
    return values


def quadratic_values(squares, cross):
    values = [0]
    for j, square in enumerate(squares):
        correction = linear_values([cross[i][j] for i in range(j)])
        values += [x ^ y ^ square for x,y in zip(values,correction)]
    return values


def exact_binary_roots(basis, target):
    d = len(basis)
    mid = d//2
    squares = [matrix_code(times(a,a)) for a in basis]
    cross = [[matrix_code(times(a,b)) ^ matrix_code(times(b,a)) for b in basis]
             for a in basis]
    left = quadratic_values(squares[:mid],cross[:mid])
    right = quadratic_values(squares[mid:],[row[mid:] for row in cross[mid:]])
    interactions = [linear_values([cross[i][j] for i in range(mid)])
                    for j in range(mid,d)]
    dest = matrix_code(target)
    for lo, a in enumerate(left):
        shifts = linear_values([table[lo] for table in interactions])
        for hi,(b,c) in enumerate(zip(right,shifts)):
            if a ^ b ^ c != dest:
                continue
            assignment = lo | (hi << mid)
            root = [xor_rows(assignment, rows) for rows in zip(*basis)]
            assert times(root,root) == target
            yield root


def audit(code):
    leave = graph6(code)
    n = len(leave)
    assert n == 16 and all(row.bit_count() == 3 for row in leave)
    target = [((1 << n)-1) ^ (1 << i) ^ row for i,row in enumerate(leave)]
    basis = linear_system(target)
    roots = list(exact_binary_roots(basis,target))
    rows = [list(map(int.bit_count, root)) for root in roots]
    survivors = sum(all(w % 4 == 0 for w in weights) for weights in rows)
    assert all(6 in weights for weights in rows)
    return dict(graph6=code, linear_dimension=len(basis), binary_roots=len(roots),
                roots_passing_mod4_diagonal=survivors)


if __name__ == "__main__":
    result = [audit(code) for code in SURVIVORS]
    assert [r["linear_dimension"] for r in result] == [15,9,11,15,19,9,19]
    assert [r["binary_roots"] for r in result] == [0,0,12,0,0,0,0]
    assert all(r["roots_passing_mod4_diagonal"] == 0 for r in result)
    print(json.dumps(result,indent=2))
