"""Check the exact density, vacancy and opposite-square expectations by enumerating coordinate replacements."""
from itertools import combinations, product


def replay(n):
    width = 1 << (n-1)
    edge_count = n*width
    edges = [(x, x | 1 << i) for i in range(n) for x in range(1 << n)
             if not x & 1 << i]
    bits = {e: 1 << k for k, e in enumerate(edges)}
    faces = []
    for i, j in combinations(range(n), 2):
        a, b = 1 << i, 1 << j
        for v in range(1 << n):
            if not v & (a | b):
                faces.append((bits[v, v+a] | bits[v+b, v+a+b],
                              bits[v, v+b] | bits[v+a, v+a+b]))
    measured = {}
    for mask in range(1 << edge_count):
        empty = opposite = 0
        for x, y in faces:
            local = mask & (x | y)
            if local == (x | y):
                break
            empty += local == 0
            opposite += local == x or local == y
        else:
            measured[mask] = (2*mask.bit_count()-edge_count, empty, opposite)
    assert len(measured) == {2: 15, 3: 2902}[n]

    protected = [
        [sum(bits[x, y] for x, y in edges[i*width:(i+1)*width]
             if x.bit_count() % 2 == parity) for parity in (0, 1)]
        for i in range(n)]
    row_mask = (1 << width)-1
    parameters = [(0, 1), (1, 3), (2, 3), (1, 1)]
    choices = list(product(range(3), repeat=n))
    # Choice 0 keeps the row; choices 1 and 2 insert its two parity patterns.
    weights = [[(2*a)**c.count(0) * (b-a)**(n-c.count(0))
                for c in choices] for a, b in parameters]
    for mask, (edge_bias, empty, opposite) in measured.items():
        rows = [[mask & (row_mask << (i*width)), *protected[i]] for i in range(n)]
        outcomes = [measured[sum(rows[i][c[i]] for i in range(n))] for c in choices]
        by_kept = {}
        for c, outcome in zip(choices, outcomes):
            kept = tuple(i for i in range(n) if c[i] == 0)
            assert by_kept.setdefault(kept, outcome) == outcome
        for (a, b), coeffs in zip(parameters, weights):
            total = (2*b)**n
            assert sum(coeffs) == total
            bias_sum = sum(w*y[0] for w,y in zip(coeffs,outcomes))
            assert b*bias_sum == a*total*edge_bias
            for j, score in ((1, empty), (2, opposite)):
                weighted = sum(w*y[j] for w,y in zip(coeffs,outcomes))
                assert b*b*weighted == a*a*total*score
    print(f"Q{n}: {len(measured)} square-free inputs, {len(choices)} row assignments each, "
          f"{len(measured)*len(choices)} outputs checked, "
          f"{len(parameters)} exact expectation triples per input")


if __name__ == "__main__":
    replay(2)
    replay(3)
