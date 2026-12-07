"""Verify the strict half-energy bound using integer copositivity on real tetrahedra."""
import hashlib
import itertools
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST = json.loads((HERE / 'manifest.json').read_bytes())
P, Q = MANIFEST['bound']


def physical_edge(u, v):
    if u > v:
        return physical_edge(v, u)
    if u == v:
        return False
    if v < 8:
        return 3 <= v - u <= 5
    if u < 8:
        return v < 14 and u // 3 == (v - 8) % 3
    if v < 14:
        return v - u in (1, 5)
    if u < 14:
        return (u - 8) % 2 == v - 14
    return (u, v) == (14, 15)


EDGES = [(i, j) for i in range(16) for j in range(i + 1, 16) if physical_edge(i, j)]
assert len(EDGES) == 41
ORDERS = tuple(itertools.permutations(range(4)))


def unit(mask):
    return tuple((mask >> v) & 1 for v in range(16))


def midpoint(a, b):
    da, db = sum(a), sum(b)
    w = [x * db + y * da for x, y in zip(a, b)]
    div = math.gcd(*w)
    return tuple(x // div for x in w)


def selection(w, word):
    assert type(word) is int and 0 <= word <= 65535 * 17 + 16
    full, pivot = divmod(word, 17)
    pivot -= 1
    assert all(w[i] for i in range(16) if full >> i & 1)
    result = [2 * w[i] if full >> i & 1 else 0 for i in range(16)]
    remainder = sum(w) - sum(result)
    if pivot < 0:
        assert remainder == 0
    else:
        assert not (full >> pivot & 1) and 0 < remainder < 2 * w[pivot]
        result[pivot] = remainder
    assert sum(result) == sum(w)
    assert all(0 <= x <= 2 * c for x, c in zip(result, w))
    return result, 2 * sum(w)


def determinant(mat):
    if not mat:
        return 1
    if len(mat) == 1:
        return mat[0][0]
    return sum(((-1) ** j) * entry * determinant([
        [x for k, x in enumerate(row) if k != j] for row in mat[1:]])
        for j, entry in enumerate(mat[0]))


def copositive(matrix):
    # A negative minimum is realized on some face. If the tangent Hessian
    # there is singular, a null direction reaches a proper minimizing face.
    for size in range(1, 5):
        for face in itertools.combinations(range(4), size):
            ind, k = face[:-1], face[-1]
            f = matrix[k][k]
            if not ind:
                if f < 0:
                    return False
                continue
            g = [matrix[i][k] - f for i in ind]
            h = [[matrix[i][j] - matrix[i][k] - matrix[j][k] + f
                  for j in ind] for i in ind]
            if any(determinant([row[:n] for row in h[:n]]) <= 0
                   for n in range(1, len(ind) + 1)):
                continue
            den = determinant(h)
            nums = [determinant([[(-g[i] if j == col else x)
                                  for j, x in enumerate(row)] for i, row in enumerate(h)])
                    for col in range(len(ind))]
            if min(nums) <= 0 or sum(nums) >= den:
                continue
            if f * den + sum(a * b for a, b in zip(g, nums)) < 0:
                return False
    return True


def proof(v, tree):
    if tree[0] == 's':
        _, i, j, left, right = tree
        assert 0 <= i < j < 4
        other = [v[k] for k in range(4) if k not in (i, j)]
        m = midpoint(v[i], v[j])
        al, aj, ah = proof([v[i], m, *other], left)
        bl, bj, bh = proof([m, v[j], *other], right)
        return al + bl, aj + bj + 1, 1 + max(ah, bh)
    words = tree[1:] if tree[0] == 'h' else tree
    assert len(words) == 4
    selected = [selection(c, p) for c, p in zip(v, words)]
    matrix = []
    for x, dx in selected:
        row = []
        for y, dy in selected:
            xy = sum(x[u]*y[v] + x[v]*y[u] for u, v in EDGES)
            row.append(2*P*dx*dy - Q*xy)
        matrix.append(row)
    assert copositive(matrix)
    return 1, 0, 0


def checked_bytes(path, digest):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    return raw


binding = MANIFEST['original_graph']
checked_bytes(HERE / binding['file'], binding['lean_sha256'])
expected = {(*triple, h) for triple in itertools.combinations(range(16), 3) for h in range(24)}
assert len(expected) == MANIFEST['orders'] == 13440
leaves = joins = depth = 0
for part in MANIFEST['parts']:
    records = json.loads(checked_bytes(HERE / part['name'], part['sha256']))
    assert len(records) == part['rows']
    for row in records:
        u, v, w, h = row[:4]
        expected.remove((u, v, w, h))
        groups = (65535 ^ (1 << u) ^ (1 << v) ^ (1 << w), 1 << u, 1 << v, 1 << w)
        masks, mask = [], 0
        for k in ORDERS[h]:
            mask |= groups[k]
            masks.append(unit(mask))
        tree = row[4] if len(row) == 5 else row[4:]
        l, n, d = proof(masks, tree)
        leaves += l
        joins += n
        depth = max(depth, d)
assert not expected
assert (leaves, joins, depth) == (
    MANIFEST['terminal_tetrahedra'], MANIFEST['bisections'], MANIFEST['maximum_depth'])
assert P*50 < Q and (Q - 50*P)*80366900 == 1913*50*Q
print(json.dumps({'orders': 13440, 'leaves': leaves, 'joins': joins,
                  'depth': depth, 'physical_edges': len(EDGES), 'upper_bound': [P,Q]}))
