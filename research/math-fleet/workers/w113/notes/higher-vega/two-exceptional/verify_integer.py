"""Verify the strict half-energy bound using integer copositivity on real triangles."""
import hashlib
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
ORDERS = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))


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


def copositive(m):
    # A symmetric 3x3 form is checked on the closed unit simplex.
    # A strict negative minimum not on an edge has a positive-definite
    # restriction to the tangent plane. A singular minimizing line hits an edge.
    a, b, c = m[0]
    _, d, e = m[1]
    _, _, f = m[2]
    if min(a, d, f) < 0:
        return False
    for x, k, y in ((a, b, d), (a, c, f), (d, e, f)):
        if k < 0 and k * k > x * y:
            return False
    A, B, C = a - 2*c + f, b - c - e + f, d - 2*e + f
    D, E = c - f, e - f
    det = A*C - B*B
    if A <= 0 or det <= 0:
        return True
    nx, ny = B*E - C*D, B*D - A*E
    if nx <= 0 or ny <= 0 or nx + ny >= det:
        return True
    return f*det + D*nx + E*ny >= 0


def proof(v, tree):
    if tree[0] == 's':
        _, i, j, left, right = tree
        assert (i, j) in ((0, 1), (0, 2), (1, 2))
        k, m = 3 - i - j, midpoint(v[i], v[j])
        al, aj, ah = proof([v[i], m, v[k]], left)
        bl, bj, bh = proof([m, v[j], v[k]], right)
        return al + bl, aj + bj + 1, 1 + max(ah, bh)
    words = tree[1:] if tree[0] == 'h' else tree
    assert len(words) == 3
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


binding = MANIFEST['residual_domains']
original = checked_bytes(HERE / binding['file'], binding['sha256'])
supports = json.loads(original)['remaining']
assert supports == MANIFEST['supports'] and len(set(supports)) == 108
expected = set()
for k, m in enumerate(supports):
    for i in range(16):
        for j in range(i + 1, 16):
            if m >> i & m >> j & 1:
                expected.update((k, i, j, h) for h in range(6))
assert len(expected) == MANIFEST['orders'] == 54624
leaves = joins = depth = 0
for part in MANIFEST['parts']:
    records = json.loads(checked_bytes(HERE / part['name'], part['sha256']))
    assert len(records) == part['rows']
    for row in records:
        k, i, j, h = row[:4]
        expected.remove((k, i, j, h))
        m = supports[k]
        sets = (m ^ (1 << i) ^ (1 << j), 1 << i, 1 << j)
        a, b, _ = ORDERS[h]
        tri = list(map(unit, (sets[a], sets[a] | sets[b], m)))
        tree = row[4] if len(row) == 5 else row[4:]
        l, b, d = proof(tri, tree)
        leaves += l
        joins += b
        depth = max(depth, d)
assert not expected
assert (leaves, joins, depth) == (
    MANIFEST['terminal_triangles'], MANIFEST['bisections'], MANIFEST['maximum_depth'])
assert P*50 < Q and (Q - 50*P)*33800 == 50*Q
print(json.dumps({'orders': 54624, 'leaves': leaves, 'joins': joins,
                  'depth': depth, 'physical_edges': len(EDGES), 'upper_bound': [P,Q]}))
