"""Erdős 552(ii): a finite-field obstruction to regular C4-free graphs.

For a hypothetical simple k-regular C4-free graph G with adjacency matrix A,
let L join distinct vertices which have no common neighbor. Diagonal counting
and uniqueness of a common neighbor give A² = (k−1)I + J − L. Regularity gives
AJ = JA = kJ, so A commutes with L and preserves the zero-sum space H over any
field. These are the identities in W103's LeaveMatrix and LeaveAction modules.

Eigenspace criterion. On U = H ∩ ker(L−λI), A restricts to T with
T² = (k−1−λ)I. If a = k−1−λ is a nonsquare in the field, dim U must be even:
det(T)² = a^dim(U). In odd dimension 2h+1 this would give a = (det(T)/a^h)².
The definition of H works even when the field characteristic divides |V|.

Specific exclusion. Let L0 be the 16-cycle plus the eight matching edges below.
It is a connected simple cubic graph. At k=4 its proposed full Gram matrix is
3I+J−L0. It is positive definite: 3I−L0 is the connected graph Laplacian and
J is positive on the constants. Its determinant is 5376². The restricted
determinant of 3I−L0 on H over the rationals is 1344², since the eigenvalue
on the complementary constant line of the full Gram matrix is 16. Nevertheless
L0 cannot be the leave of a 4-regular C4-free graph. Over F5 the 1-eigenspace
has dimension one: det(L0−I)=−80 and the principal minor deleting vertex 0
is −44. Every vector in that eigenspace has sum zero, since 3−1 is a unit.
But 4−1−1=2 is a nonsquare in F5.

Cyclic covers. For every s≥0 take k=4+160s and t=1+70s+1600s². Then t is odd
and prime to 5, and 16t=k²−k+4 is exactly the order required for a cubic leave.
No regular cyclic t-sheeted graph cover L of L0 is the leave of a k-regular
C4-free graph. Indeed, over an algebraic closure of F5 the deck generator
diagonalizes (its order t is prime to 5). On the fixed subspace the action of
L is that of L0, by the covering property. The standard dot product pairs the
deck-character spaces for ζ and ζ⁻¹ nondegenerately, pairing no other spaces.
As L is symmetric, its two actions on such a pair are dual and the nullities
of L−I are equal. Because t is odd, the only self-inverse character is 1.
Thus the total 1-eigenspace has odd dimension, already over F5 by invariance
of matrix rank under field extension. Regularity again puts it in H. The
scalar k−2 is still 2 modulo 5. This argument puts no symmetry assumption on
the putative adjacency A. Connected examples of candidate covers exist for
every t: in the cyclic voltage lift give one edge outside a spanning tree
voltage 1 in one orientation, −1 in reverse, and every other edge voltage 0.

Scope. This eliminates a family of possible leaves for arbitrarily large k.
Other cubic leaves at those orders and other leave degrees remain possible.
The existence question for arbitrary regular C4-free graphs in Erdős 552(ii)
is open. The executable part checks the base certificate with integer arithmetic.
"""

from fractions import Fraction
from math import prod

MATCHING = ((0, 11), (1, 14), (2, 15), (3, 6),
            (4, 13), (5, 12), (7, 9), (8, 10))


def determinant(rows):
    a = [[Fraction(value) for value in row] for row in rows]
    sign = 1
    for col in range(len(a)):
        pivot = next((i for i in range(col, len(a)) if a[i][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            a[pivot], a[col] = a[col], a[pivot]
            sign = -sign
        for i in range(col + 1, len(a)):
            scale = a[i][col] / a[col][col]
            for j in range(col, len(a)):
                a[i][j] -= scale * a[col][j]
    value = sign * prod(row[i] for i, row in enumerate(a))
    assert value.denominator == 1
    return value.numerator


def verify():
    n = 16
    leave = [[0] * n for _ in range(n)]
    for i, j in (*((i, (i + 1) % n) for i in range(n)), *MATCHING):
        assert i != j and not leave[i][j]
        leave[i][j] = leave[j][i] = 1
    assert all(sum(row) == 3 for row in leave)
    shift = [[x - int(i == j) for j, x in enumerate(row)]
             for i, row in enumerate(leave)]
    gram = [[3 * int(i == j) + 1 - x for j, x in enumerate(row)]
            for i, row in enumerate(leave)]
    assert determinant(shift) == -80
    assert determinant([r[1:] for r in shift[1:]]) == -44
    assert determinant(gram) == 5376**2 == 16 * 1344**2
    assert {v*v % 5 for v in range(5)} == {0, 1, 4}
    return "16-vertex certificate verified"


if __name__ == "__main__":
    print(verify())
