"""Enumerate two regular projections of affine spaces over F3 using only stdlib."""

from itertools import combinations, product
import json


def points(n):
    return list(product(range(3), repeat=n))


def third(x, y):
    return tuple(-(a + b) % 3 for a, b in zip(x, y))


def hull(seed):
    current = frozenset(seed)
    while True:
        new = current | {third(x, y) for x, y in combinations(current, 2)}
        if new == current:
            return new
        current = new


def lines_on(pts):
    return {frozenset((x, y, third(x, y))) for x, y in combinations(pts, 2)}


def order_three():
    pts = points(3)
    lines = lines_on(pts)
    base_lines = lines_on(points(2))
    planes = {hull(triple) for triple in combinations(pts, 3)
              if frozenset(triple) not in lines}
    strips = {frozenset(x for x in pts if x[:2] in line) for line in base_lines}
    images = [frozenset(x[:2] for x in plane) for plane in planes - strips]
    assert (len(pts), len(lines), len(planes), len(strips)) == (27, 117, 39, 12)
    assert strips <= planes and all(len(plane) == 9 for plane in planes)
    assert all(len(image) == 9 for image in images)
    assert all(len(image & line) == 3 for image in images for line in base_lines)
    # Test the pencil double count independently on every singleton/thick
    # assignment of this base; only the two constant assignments are uniform.
    base = points(2)
    constant_sums = 0
    for weights in product((1, 3), repeat=len(base)):
        weight = dict(zip(base, weights))
        sizes = {line: sum(weight[x] for x in line) for line in base_lines}
        for a in base:
            assert sum(size for line, size in sizes.items() if a in line) == (
                sum(weights) + 3 * weight[a])
        if len(set(sizes.values())) == 1:
            assert len(set(weights)) == 1
            constant_sums += 1
    assert constant_sums == 2
    return dict(constant_strip_sum_weightings=constant_sums, weightings=512, source=27, base=9, degree=3, source_lines=len(lines),
                source_planes=len(planes), strips=len(strips), strip_size=9,
                transverse_planes=len(images), triangle_size=9, pencil_bound=9)


def translate(flat, v):
    return frozenset(tuple((a + b) % 3 for a, b in zip(x, v)) for x in flat)


def mul9(x, y):
    # Coordinates in F3[i], i^2=-1.
    a, b = x
    c, d = y
    return ((a * c - b * d) % 3, (a * d + b * c) % 3)


def order_nine():
    base = points(4)
    origin = (0,) * 4
    pairs = points(2)
    slopes = [{x + mul9(s, x) for x in pairs} for s in pairs]
    slopes.append({(0, 0) + x for x in pairs})
    base_lines = {translate(flat, v) for flat in slopes for v in base}
    assert len(base_lines) == 90
    basis_pairs = (p for p in combinations(base[1:], 2) if third(*p) != origin)
    f3_directions = {hull((origin, *pair)) for pair in basis_pairs}
    assert len(f3_directions) == 130
    transverse = {translate(flat, v) for flat in f3_directions - base_lines for v in base}
    assert len(transverse) == 1080 and all(len(flat) == 9 for flat in transverse)
    for flat in transverse:
        intersections = [len(line & flat) for line in base_lines]
        assert set(intersections) == {0, 1, 3}
        assert intersections.count(3) == 12
        assert intersections.count(1) == 54
    src = points(5)
    strips = {frozenset(x for x in src if x[:4] in line) for line in base_lines}
    assert all(len(strip) == 27 and hull(strip) == strip for strip in strips)
    return dict(source=243, base=81, degree=3, base_lines=len(base_lines),
                strips=len(strips), strip_size=27, transverse_images=len(transverse),
                triangle_size=9, tangent_lines_per_image=54, pencil_bound=21)


def projective_order_three():
    # Unique homogeneous representatives with first nonzero coordinate 1.
    proj = [p for p in points(3) if next((a for a in p if a), None) == 1]
    lines = [frozenset(i for i, x in enumerate(proj)
                       if sum(a*b for a, b in zip(x, normal)) % 3 == 0)
             for normal in proj]
    assert len(proj) == len(lines) == 13 and all(len(line) == 4 for line in lines)
    pencils = [[j for j, line in enumerate(lines) if i in line] for i in range(13)]
    equal_sums = 0
    for weights in product((1, 3), repeat=13):
        sizes = [sum(weights[i] for i in line) for line in lines]
        total = sum(weights)
        for i, pencil in enumerate(pencils):
            assert sum(sizes[j] for j in pencil) == total + 3*weights[i]
        if len(set(sizes)) == 1:
            assert len(set(weights)) == 1
            equal_sums += 1
    assert equal_sums == 2
    return dict(points=13, lines=13, line_size=4, weightings=2**13,
                constant_strip_sum_weightings=equal_sums)


if __name__ == "__main__":
    print(json.dumps({"AG(3,3) to AG(2,3)": order_three(),
                      "AG(5,3) to AG(2,9)": order_nine(),
                      "PG(2,3) weights": projective_order_three()}, indent=2, sort_keys=True))
