"""Exact monomial certificate for joint rank tangency and incompatible second jets."""
import json
from pathlib import Path
from itertools import combinations_with_replacement
from quartic_symbol import determinant
from verify_radial import matrix


def unpack(sparse):
    vec = [0] * 30
    for i, value in sparse:
        vec[i] = int(value)
    return vec


def apply(mat, vec):
    return [sum(a*b for a, b in zip(row, vec)) for row in mat]


def slice_of(vec, i):
    return dict(zip(triples, vec[10*i:10*(i+1)]))


def contract(cubic, i):
    return [cubic.get(tuple(sorted((i, j, k))), 0)
            for j, k in combinations_with_replacement(range(3), 2)]


packet = json.loads(Path(__file__).with_name('rank-obstruction.json').read_text())
cubic = {(0, 0, 0): -1, (0, 1, 1): 1}
rows, columns, mat = matrix(3, cubic)
triples = [t for i, t in columns if i == 0]
rs, cs = packet['rows'], packet['columns']
assert len(rows) == 45 and len(columns) == 30
assert len(set(rs)) == len(set(cs)) == 28
assert determinant([[mat[r][i] for i in cs] for r in rs]) == packet['determinant'] != 0
j, n = map(unpack, packet['kernel'])
assert j[4] == -3 and j[29] == 0 and n == [0]*29 + [1]
assert not any(apply(mat, j)) and not any(apply(mat, n))
assert j == unpack(packet['J'])
pre = [[unpack(entry) for entry in row] for row in packet['preimages']]
for i in range(3):
    direction = matrix(3, slice_of(j, i))[2]
    for h, preimage in zip((j, n), pre[i]):
        assert apply(direction, h) == apply(mat, preimage)

# Flattening takes e_i to C(e_i,*,*); in symmetric-pair order these span its image.
basis = [contract(cubic, i) for i in range(3)]
assert basis == [[-1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0]*6]
assert [contract(slice_of(j, i), 2) for i in range(3)] == [
    [-3*x for x in basis[1]], [3*x for x in basis[0]], [0]*6]
assert contract(slice_of(n, 2), 2)[-1] == 1

# In the zzzz output-z row with spatial derivative z, no P_C(H_z) term survives.
r = rows.index((2, (2, 2, 2, 2)))
assert not any(mat[r])
bilinear = [[apply(matrix(3, slice_of(v, 2))[2], w)[r] for w in (j, n)] for v in (j, n)]
assert bilinear == [[0, 0], [0, 3]]

# For jet j, the particular second-derivative slices are -pre[i][0].
# Neither homogeneous solution in either slice changes this mixed-partial defect.
a = columns.index((1, (0, 0, 1)))
b = columns.index((0, (0, 0, 1)))
assert all(v[a] == v[b] == 0 for v in (j, n))
curl = -pre[0][0][a] + pre[1][0][b]
assert curl == -33
print(json.dumps({'symbol_rank': 28, 'flattening_rank': 2,
                  'common_first_order_tangent_kernel_dimension': 1,
                  'pure_null_quadratic_coefficient': bilinear[1][1],
                  'remaining_mixed_partial_obstruction': curl,
                  'jet_of_any_twice_differentiable_solution_at_cubic': 'zero'}, indent=2))
