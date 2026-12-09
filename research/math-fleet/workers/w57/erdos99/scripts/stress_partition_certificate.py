from itertools import combinations, product

E = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def vecsum(vs):
    return tuple(map(sum, zip((0, 0), *vs)))


def twice_dot(a, b):
    return 2*a[0]*b[0] + a[0]*b[1] + a[1]*b[0] + 2*a[1]*b[1]


def triple(x):
    color = (x[0] + 2*x[1]) % 3
    a = x if color == 0 else sub(x, E[color-1])
    return frozenset((a, add(a, E[0]), add(a, E[1])))


# The subset I of isolated missing neighbors must avoid every other
# missing neighbor in the cyclic six-neighbor ring. This includes all
# locally possible isolated-neighbor patterns for any vacancy set.
patterns = 0
for mask in range(64):
    F = {i for i in range(6) if mask >> i & 1}
    eligible = {i for i in F if (i-1) % 6 not in F and (i+1) % 6 not in F}
    for r in range(len(eligible)+1):
        for iso in combinations(sorted(eligible), r):
            w = {i: 1 for i in range(6) if i not in F}
            for i in iso:
                w[(i-1) % 6] += 1
                w[(i+1) % 6] += 1
            force = vecsum([(w[i]*E[i][0], w[i]*E[i][1]) for i in w])
            residual = vecsum([E[i] for i in F.difference(iso)])
            assert force == (-residual[0], -residual[1])
            assert sum(w.values()) == 6-len(F)+2*len(iso) <= 9
            patterns += 1

# Each label is in exactly its designated partition triple; each triple
# consists of mutual unit neighbors, and all its labels give it back.
for x in product(range(-20, 21), repeat=2):
    t = triple(x)
    assert x in t and len(t) == 3
    assert all(twice_dot(sub(a, b), sub(a, b)) == 2 for a, b in combinations(t, 2))
    assert all(triple(a) == t for a in t)

# Exhaust every subset of a 3x3 axial box. Verify the combinatorial
# partition bound and the exact longitudinal summation by parts for
# a deterministic arbitrary integer displacement field. Axial dot
# products are doubled, so no floating point arithmetic is used.
box = tuple(product(range(-1, 2), repeat=2))
for mask in range(1 << len(box)):
    S = {x for i, x in enumerate(box) if mask >> i & 1}
    R = S | {add(x, e) for x in S for e in E}
    h = len(R-S)
    ts = {triple(x) for x in S}
    full = {t for t in ts if t <= S}
    assert 3*(len(full)+h) >= len(S)
    assert sum(len(t & S) for t in ts) == len(S)
    assert all((t-S) <= R-S for t in ts)
    edges = {tuple(sorted((x, add(x, e)))) for x in S for e in E}
    u = {x: (2*x[0]+x[1]+1, x[0]-3*x[1]-2) for x in S}
    T = lambda a, b: twice_dot(sub(b, a), sub(u.get(b, (0, 0)), u.get(a, (0, 0))))
    assert sum(T(a, b) for a, b in edges) == 0
    crossing = [(a, b) for a, b in edges if (a in S) != (b in S)]
    assert len(crossing) <= 6*h
print(f'PASS: {patterns} local missing/isolated-neighbor patterns')
print('PASS: 1681 partition labels and 512 finite label subsets; exact strain cancellation')
