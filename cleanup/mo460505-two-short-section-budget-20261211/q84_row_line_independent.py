from itertools import product

P = [p for p in product(range(3), repeat=3)
     if next((x for x in p if x), 0) == 1]
B = (1, 0, 0, 0, 1, 0)

def ev(a, p):
    return tuple(sum(x*y for x, y in zip(a[i:i+3], p)) % 3
                 for i in (0, 3))

nr = na = nf = 0
for a in product(range(3), repeat=6):
    V = [[(0, 0), ev(B, p), ev(a, p)] for p in P]
    pairs = [(0, 1, 2), (0, 2, 1), (1, 2, 0)]
    K = [[i for i, v in enumerate(V) if v[x] == v[y]] for x, y, _ in pairs]
    if any(len(k) != 1 for k in K):
        continue
    nr += 1
    ks = [k[0] for k in K]
    bad = {p for p, (x, y, h) in zip(ks, pairs)
           if any(V[p][x][c] == V[p][h][c] for c in (0, 1))}
    for z in range(13):
        if bad - {z}:
            continue
        na += 1
        for c in (0, 1):
            equal = {i for i, v in enumerate(V) if len({w[c] for w in v}) == 1}
            if len(equal - {z}) < 2:
                continue
            nf += 1
            assert len(equal) == 4 and z in equal and ks == [z]*3
            assert all(len({w[1-c] for w in V[p]}) == 3 for p in equal - {z})
print(nr, na, nf)
assert (nr, na, nf) == (531, 711, 6)
