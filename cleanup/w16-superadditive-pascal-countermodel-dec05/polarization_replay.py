from itertools import combinations

count = checks = 0
for n in range(2, 7):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [0] * n
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        a = [i for i in range(n) if 2 * adj[i].bit_count() <= n - 1]
        b = [i for i in range(n) if i not in a]
        if len(a) < len(b):
            adj = [((1 << n)-1) ^ (1 << i) ^ adj[i] for i in range(n)]
            a, b = b, a
        if not b:
            continue
        M, L = len(a), len(b)
        am = sum(1 << i for i in a)
        bm = sum(1 << i for i in b)
        p = max([0] + [(adj[i] & adj[j]).bit_count()
                      for i, j in combinations(a, 2)]
                    + [(((1 << n)-1) & ~(adj[i] | adj[j] | (1 << i) | (1 << j))).bit_count()
                       for i, j in combinations(b, 2)])
        X = sum((adj[i] & bm).bit_count() for i in a)
        Y = M*L-X
        D = sum((adj[i] & am).bit_count() for i in a)
        assert X*X <= L*(X+p*M*(M-1))
        assert Y*Y <= M*(Y+p*L*(L-1))
        assert L <= 4*(p+1)
        assert D*D*L <= M*L*(D+p*M*(M-1)+X)-M*X*X
        count += 1
        checks += 4
assert (count, checks) == (29844, 119376)
print(f'{count=} {checks=} all passed; p is the exact maximum within-class same-color codegree, no assumption on actual Ramsey avoidance')
