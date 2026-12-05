import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path


def prepend(residue, point):
    x, y = point
    return residue + x + y, 2 * y - x


def norm(x, y):
    p, q = x[0] - y[0], x[1] - y[1]
    return p * p - p * q + q * q


def digits(z, length):
    for _ in range(length):
        x, y = z
        digit = (x + y) % 3
        t = (x + y - digit) // 3
        yield digit
        z = x - digit - t, t


def evaluate(depth):
    tips = [(0, 0), (1, 0), (0, -1)]
    sites = []
    for prefix in itertools.product(range(2), repeat=depth):
        triangle = tips
        for bit in reversed(prefix):
            triangle = [prepend(bit, tip) for tip in triangle]
        assert {norm(p, q) for p, q in itertools.combinations(triangle, 2)} == {3**depth}
        sites.extend(triangle)
    size = len(sites)
    assert size == len(set(sites)) == 3 * 2**depth
    multiplicities = Counter(norm(p, q) for p, q in itertools.combinations(sites, 2))
    branch = [defaultdict(set) for _ in range(depth + 2)]
    for site in sites:
        code = tuple(digits(site, len(branch)))
        for k, d in enumerate(code):
            branch[k][code[:k]].add(d)
    bad = [k for k, groups in enumerate(branch) if any(len(s) == 3 for s in groups.values())]
    assert bad == [depth]
    rare = sum(count <= size for count in multiplicities.values())
    assert rare >= depth
    return dict(depth=depth, sites=size, triangles=2**depth, exceptional_depths=bad,
                distances=len(multiplicities), rare=rare, proved_lower_bound=depth)


if __name__ == '__main__':
    table = [evaluate(depth) for depth in range(9)]
    Path(__file__).with_name('eisenstein-family-check.json').write_text(json.dumps(table, indent=2)+'\n')
    for row in table:
        print(row['depth'], row['sites'], row['rare'], row['exceptional_depths'])
