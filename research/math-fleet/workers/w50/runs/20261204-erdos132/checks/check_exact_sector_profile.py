#!/usr/bin/env python3
"""Check the twelve-sector certificate for the explicit Eisenstein triangles."""
import json

WINNERS = (11, 0, 1, 2, 3, 10)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def step(a):
    x, y = a
    return x + y, 2 * y - x


def scale(a, s):
    return a[0] * s, a[1] * s


def q(a):
    x, y = a
    return x*x - x*y + y*y


def polar(a, b):
    x, y = a
    u, v = b
    return 2*x*u - x*v - y*u + 2*y*v


def probes():
    normals = [(4, 1)]
    for _ in range(11):
        normals.append(step(normals[-1]))
    return normals


def support(m, n):
    assert m >= 1
    diff = (1, 0)
    u = (1, 0)
    tips = [(0, 0), (1, 0), (0, -1)]
    word = []
    for k in range(m):
        b = polar(n, u)
        assert b != 0
        if k:
            word.append(b > 0)
            diff = plus(diff, scale(u, 1 if b > 0 else -1))
        u = step(u)
        tips = list(map(step, tips))
    ranks = sorted(range(3), key=lambda t: polar(n, tips[t]))
    assert len({polar(n, t) for t in tips}) == 3
    return plus(diff, minus(tips[ranks[-1]], tips[ranks[0]])), (tuple(word), ranks[-1], ranks[0])


def certificate():
    normals = probes()
    small = []
    for m in range(1, 6):
        rows = [support(m, n) for n in normals]
        peak = max(q(v) for v, _ in rows)
        labels = {labels for v, labels in rows if q(v) == peak}
        assert len(labels) == (2 if m == 1 else 1)
        small.append(dict(m=m, peak=peak, maximizing_unordered_pairs=len(labels)))
    table = []
    for r, winner in enumerate(WINNERS):
        xs = [support(r+6, n)[0] for n in normals]
        ys = [support(r+12, n)[0] for n in normals]
        vs = [minus(y, x) for x, y in zip(xs, ys)]
        row = []
        for i in range(12):
            if i == winner:
                continue
            a = q(vs[winner]) - q(vs[i])
            b = polar(xs[winner], vs[winner]) - polar(xs[i], vs[i])
            c = q(xs[winner]) - q(xs[i])
            assert a >= 0 and b >= 0 and c > 0
            row.append(dict(sector=i, quadratic=a, linear=b, constant=c))
        table.append(dict(residue=r, winning_sector=winner, other_sectors=row))
    return dict(small_cases=small, comparisons=table)


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
