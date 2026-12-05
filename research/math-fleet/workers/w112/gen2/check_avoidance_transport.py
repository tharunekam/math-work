"""Exercise signed ridge elimination on the original oriented simplex."""

from collections import Counter, deque
from itertools import combinations
from random import Random

random = Random(364725)


def outside_vertices(V, r):
    return [v for v in V if v not in r]


def orientation_sign(t, v):
    return (-1) ** sum((w < v for w in t))


def adjoin(s, *vs):
    return frozenset(s.union(vs))


def boundary(c):
    result = Counter()
    for t, value in c.items():
        for v in t:
            result[t - {v}] += value * orientation_sign(t, v)
    return {s: g for s, g in result.items() if g}


def safe(t, seen):
    return not any((s <= t for s in seen))


def removal_order(V, n, R):
    k = len(V) - n
    if len(R) < k or any((not any((v in r for r in R)) for v in V)):
        return (list(R), 'ordinary')
    private = {r: [v for v in r if all((v not in s for s in R if s != r))] for r in R}
    for q, candidates in private.items():
        if not candidates:
            last = next((r for r in R if r != q))
            return ([r for r in R if r != last] + [last], 'nonminimal')
    X = {private[r][0] for r in R}
    Y = frozenset(V - X)
    assert len(Y) == n
    return ([Y] + list(R), 'minimal-central')


def check_case(V, n, R, counts):
    sequence, kind = removal_order(V, n, R)
    top = [frozenset(t) for t in combinations(sorted(V), n + 1)]
    high = [frozenset(t) for t in combinations(sorted(V), n + 2)]
    # Start with an avoiding filling, then perturb it by signed simplex boundaries.
    start = {t: random.randint(-2, 2) for t in top if safe(t, sequence)}
    f = Counter(start)
    for T in high:
        if random.randrange(2):
            f.update(boundary({T: random.choice([-2, -1, 1, 2])}))
    z = boundary(f)
    assert all((z.get(r, 0) == 0 for r in sequence))
    seen = []
    selected = []
    moves = 0
    for r in sequence:
        vertices = [v for v in outside_vertices(V, r) if safe(adjoin(r, v), seen)]
        assert vertices
        root = vertices[0]
        selected.append(adjoin(r, root))
        # The breadth-first tree routes all coefficients towards a single root.
        parents = {root: None}
        walk = deque([root])
        while walk:
            v = walk.popleft()
            for w in vertices:
                if w not in parents and safe(adjoin(r, v, w), seen):
                    parents[w] = v
                    walk.append(w)
        assert set(parents) == set(vertices)
        for child in reversed(list(parents)):
            parent = parents[child]
            if parent is None:
                continue
            t = adjoin(r, child)
            if f[t]:
                T = adjoin(t, parent)
                multiplier = -f[t] * orientation_sign(T, parent)
                f.update(boundary({T: multiplier}))
                moves += 1
                assert f[t] == 0
        seen.append(r)
        assert all((not val or safe(t, seen) for t, val in f.items()))
        assert boundary(f) == z
    assert len(set(selected)) == len(sequence)
    for i, t in enumerate(selected):
        assert sequence[i] < t and all((not s <= t for s in sequence[:i]))
    counts[kind] += 1
    return moves
counts = Counter()
transfers = 0
for m in range(4, 9):
    V = frozenset(range(m))
    for n in range(2, m - 1):
        k = m - n
        ridges = [frozenset(t) for t in combinations(range(m), n)]
        for _ in range(140):
            N = random.randrange(1, k + 1)
            R = random.sample(ridges, N)
            transfers += check_case(V, n, R, counts)
        if n >= 2 and k >= 2:
            X = list(range(k))
            Y = frozenset(range(k, m))
            for off in range(12):
                ys = [k + (i + off) % n for i in range(k)]
                if len(set(ys)) == 1:
                    continue
                R = [adjoin(Y - {yi}, xi) for xi, yi in zip(X, ys)]
                transfers += check_case(V, n, R, counts)
print(dict(counts), 'total', sum(counts.values()), 'nonzero transfers', transfers)
