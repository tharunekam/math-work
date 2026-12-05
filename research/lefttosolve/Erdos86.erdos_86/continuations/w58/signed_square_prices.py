"""Replay signed-square identities and the exact dimension-three price envelope."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def geometry(n):
    width = 1 << (n - 1)

    def edge(vertex, axis):
        low = vertex & ((1 << axis) - 1)
        return 1 << (axis * width + low + ((vertex >> (axis + 1)) << axis))

    stars = [sum(edge(v, i) for i in range(n)) for v in range(1 << n)]
    faces = []
    for i, j in combinations(range(n), 2):
        for v in range(1 << n):
            if v & ((1 << i) | (1 << j)):
                continue
            along_i = edge(v, i) | edge(v ^ (1 << j), i)
            along_j = edge(v, j) | edge(v ^ (1 << i), j)
            faces.append((along_i | along_j, along_i, along_j))
    return stars, faces


def measure(mask, n, stars, faces):
    assert mask >= 0 and mask.bit_length() <= n * (1 << (n - 1))
    counts = Counter()
    for face, parallel_i, parallel_j in faces:
        edges = mask & face
        if edges == face:
            return None
        counts["empty"] += edges == 0
        counts["opposite"] += edges in (parallel_i, parallel_j)
    moment = sum((2 * (mask & star).bit_count() - n) ** 2 for star in stars)
    signed = counts["empty"] - counts["opposite"]
    assert moment == n * (1 << n) + 8 * signed
    density = Fraction(mask.bit_count(), n * (1 << (n - 1)))
    balance = Fraction(signed, len(faces))
    mean_square = Fraction(moment, n * n * (1 << n))
    assert (2 * density - 1) ** 2 <= mean_square
    assert (n * mean_square - 1) / (n - 1) == balance
    return density, balance


def hull_slopes(points):
    # Each point on the upper convex chain has coordinates (signed balance, density).
    # For a fixed balance keep only the highest density.
    best = {}
    for p, s in points:
        best[s] = max(best.get(s, p), p)
    hull = []
    for x, y in sorted(best.items()):
        while len(hull) >= 2:
            x0, y0 = hull[-2]
            x1, y1 = hull[-1]
            if (y1-y0) * (x-x1) > (y-y1) * (x1-x0):
                break
            hull.pop()
        hull.append((x, y))
    slopes = {(y1-y0)/(x1-x0) for (x0, y0), (x1, y1) in zip(hull, hull[1:])}
    return sorted(v for v in slopes if v > 0)


def three_cube():
    points = Counter()
    stars, faces = geometry(3)
    for mask in range(1 << 12):
        point = measure(mask, 3, stars, faces)
        if point is not None:
            points[point] += 1
    assert sum(points.values()) == 2902
    breaks = hull_slopes(points)
    samples = [Fraction(0)] + [(a+b)/2 for a, b in zip([0]+breaks, breaks)] + [breaks[-1]+1]
    print("Q3 square-free graphs", sum(points.values()), "price breakpoints", *breaks)
    for price in samples:
        value = max(p-price*s for p, s in points)
        opt = sorted((str(p), str(s)) for p, s in points if p-price*s == value)
        print("price", price, "value", value, "optimizing (density, balance)", opt)
    for a in breaks:
        assert len({(p,s) for p,s in points if p-a*s == max(x-a*y for x,y in points)}) >= 2


def check_selector_layers():
    n, k = 3, 2
    base = geometry(n)
    total = geometry(n+k)
    masks = [g for g in range(1 << 12) if measure(g, n, *base) is not None]
    width = 1 << (n-1)
    alpha = Fraction(n, n+k)
    for sample in range(64):
        layers = [masks[(47*sample + j*j*131 + j*73) % len(masks)] for j in range(1 << k)]
        combined = 0
        densities = []
        second_moments = []
        for j, graph in enumerate(layers):
            p, s = measure(graph, n, *base)
            densities.append(p)
            second_moments.append(((n-1)*s+1)/n)
            for axis in range(n):
                row = (graph >> (axis*width)) & ((1 << width)-1)
                combined |= row << (axis*(width << k)+j*width)
        new_p, new_s = measure(combined, n+k, *total)
        mean_p = sum(densities) / len(layers)
        mean_R = sum(second_moments) / len(layers)
        new_R = (((n+k)-1)*new_s+1)/(n+k)
        assert new_p == alpha*mean_p
        assert new_R == alpha**2*mean_R + 2*alpha*(alpha-1)*(2*mean_p-1) + (alpha-1)**2
    print("64 heterogeneous Q3 four-layer joins checked on every Q5 face")


def check_catalogue(n, paths):
    seen = set()
    for path in paths:
        seen.update(int(row, 16) for row in path.read_text().splitlines() if row)
    stars, faces = geometry(n)
    points = Counter(measure(g,n,stars,faces) for g in seen)
    assert None not in points
    print("Q"+str(n), "graphs", len(seen), "profiles (p,s,count)",
          sorted((str(p),str(s),count) for (p,s),count in points.items()))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--q7", type=Path, nargs="+")
    cli.add_argument("--q8", type=Path, nargs="+")
    args = cli.parse_args()
    three_cube()
    check_selector_layers()
    for n, paths in ((7, args.q7), (8, args.q8)):
        if paths:
            check_catalogue(n, paths)
