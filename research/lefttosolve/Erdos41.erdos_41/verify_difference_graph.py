"""Exact finite checks for B3 Cayley graph stability and bipartite witnesses."""

from collections import Counter
from itertools import combinations, combinations_with_replacement


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def is_b3(a):
    seen = set()
    for triple in combinations_with_replacement(a, 3):
        total = sum(triple)
        if total in seen:
            return False
        seen.add(total)
    return True


def validate():
    cases = 0
    dense = 0
    xs = list(subsets(tuple(range(9))))[1:]
    for a in subsets(tuple(range(11))):
        if len(a) < 2 or not is_b3(a):
            continue
        ds = {u-v for u in a for v in a}
        for x in xs:
            n = len(x)
            edges = sum(u-v in ds for u, v in combinations(x, 2))
            missing = n*(n-1)//2-edges
            rows = Counter(u-v for u in x for v in a)
            cols = Counter(u+v for u in x for v in a)
            w = max(max(rows.values()), max(cols.values()))
            if edges:
                assert 4*edges <= n*(n+2*w-4)
            if w >= 2:
                assert (n-w)*(w-2) <= missing
            if n >= 8 and 32*missing <= n*n:
                assert n*(n-w) <= 10*missing
                dense += 1
            cases += 1

    for keep in (36, 48, 72, 100):
        clique = [4**i for i in range(keep)]
        ds = {u-v for u in clique for v in clique}
        for extras in range(4):
            x = clique+[4**(keep+10+j) for j in range(extras)]
            n = len(x)
            missing = sum(u-v not in ds for u, v in combinations(x, 2))
            rows = Counter(u-v for u in x for v in clique)
            cols = Counter(u+v for u in x for v in clique)
            w = max(max(rows.values()), max(cols.values()))
            assert w == keep
            if 32*missing <= n*n:
                k = n-w
                assert 2*k <= n-2 and k*(n-2-k) <= missing
                assert n*k <= 10*missing
                dense += 1

    # Each stage preserves all older differences inside its witness window.
    old = [0, 1]
    prior = []
    for m in range(2, 6):
        q = 10*(max(old) + 1)
        u = [4**(2*i) for i in range(m)]
        v = [4**(2*i+1) for i in range(m)]
        shift = 10*max(u+v)
        left = [q*i for i in u]
        right = [q*(shift+i) for i in v]
        assert is_b3(left+right)
        gaps = sorted({v-u for v in right for u in left})
        assert len(gaps) == m*m and max(gaps) < 2*min(gaps)
        radix = 10*(max(gaps) + max(old) + 1)
        pairs = [(radix*10**i, radix*10**i + d) for i, d in enumerate(gaps)]
        old = sorted(old+[v for p in pairs for v in p])
        assert is_b3(old)
        prior.append((left, right))
        ds = {u-v for u in old for v in old}
        for a, b in prior:
            assert all(u-v in ds for u in a for v in b)
            assert all(u-v not in ds for u, v in combinations(a, 2))
            assert all(u-v not in ds for u, v in combinations(b, 2))
    print(f'{cases} induced finite graphs, {dense} near-complete cases; '
          f'one {len(old)}-point B3 prefix retains induced K_(m,m) for m=2,3,4,5')


if __name__ == '__main__':
    validate()
