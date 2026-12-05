"""Audit ordered 15-point witnesses with two integer convexity tests."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'points.json'
# Triple starts and signs in each canonical case, before deleting a label.
TURNS = {
    1: {2: -1, 5: -1, 6: 1, 7: 1, 8: -1, 11: -1},
    2: {2: -1, 5: -1, 6: 1, 7: 1, 8: -1, 11: 1},
    3: {2: 1, 5: -1, 6: 1, 7: 1, 8: -1, 11: 1},
}

def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def hull(points, indices):
    """Andrew's monotone chain; indices are ordered by strictly increasing x."""
    def half(order):
        chain = []
        for i in order:
            while len(chain) > 1 and area(points[chain[-2]], points[chain[-1]], points[i]) <= 0:
                chain.pop()
            chain.append(i)
        return chain
    return half(indices)[:-1] + half(reversed(indices))[:-1]

def triangle_interiors(points):
    """A triple's integer mask records every point strictly inside its triangle."""
    inside = {}
    for a,b,c in combinations(range(len(points)), 3):
        mask = 0
        for i,p in enumerate(points):
            sides = [area(points[a], points[b], p), area(points[b], points[c], p),
                     area(points[c], points[a], p)]
            if min(sides) > 0 or max(sides) < 0:
                mask |= 1 << i
        inside[a,b,c] = mask
    return inside

def check_geometry(points):
    indices = range(len(points))
    assert len(points) == 15
    assert all(isinstance(z, int) for p in points for z in p)
    assert all(p[0] < q[0] for p,q in zip(points, points[1:]))
    signs = {s: area(*(points[i] for i in s)) for s in combinations(indices, 3)}
    min_area = min(map(abs, signs.values()))
    assert min_area > 0
    inside = triangle_interiors(points)
    sizes = Counter()
    five_count, five_example = 0, None
    for s in combinations(indices, 5):
        if len(hull(points, s)) == 5:
            five_count += 1
            if five_example is None:
                five_example = list(s)
    for s in combinations(indices, 6):
        size = len(hull(points, s))
        sizes[size] += 1
        mask = sum(1 << i for i in s)
        # In general position a non-extreme point lies inside a triangle on other points.
        has_interior = any(inside[t] & mask for t in combinations(s, 3))
        assert (size < 6) == has_interior, s
    assert sizes[6] == 0 and five_count > 0 and sum(sizes.values()) == 5005
    orientation_word = bytes(int(value > 0) for value in signs.values())
    return dict(hull_size_for_six={str(n): sizes[n] for n in range(3, 7)},
                convex_fives=five_count, first_convex_five=five_example,
                minimum_absolute_determinant=min_area, whole_hull=hull(points, indices),
                ordered_orientation_sha256=sha256(orientation_word).hexdigest())

def main():
    raw = SOURCE.read_bytes()
    rows = json.loads(raw)
    assert set(rows) == {f'{case}-{d}' for case in TURNS for d in range(16)}
    audits = {}
    descriptions = {}
    total = Counter()
    survival = Counter()
    for case,forced in TURNS.items():
        for omitted in range(16):
            name = f'{case}-{omitted}'
            row = rows[name]
            points = tuple(zip(row['x'], row['y'], strict=True))
            if points not in descriptions:
                descriptions[points] = check_geometry(points)
            stats = descriptions[points]
            assert row['min_area'] == stats['minimum_absolute_determinant']
            labels = [v for v in range(16) if v != omitted]
            survives = []
            for a,sign in forced.items():
                triple = (a, a+1, a+2)
                if omitted not in triple:
                    det = area(*(points[labels.index(i)] for i in triple))
                    assert det*sign > 0
                    survives.append(a)
            total.update(stats['hull_size_for_six'])
            survival[len(survives)] += 1
            audits[name] = dict(surviving_original_starts=survives, **stats)
    summary = dict(cases=len(rows), unique_ordered_coordinate_lists=len(descriptions),
                   unique_ordered_orientation_words=len({r['ordered_orientation_sha256'] for r in audits.values()}),
                   six_subsets_per_case=5005, total_six_subsets=sum(total.values()),
                   hull_size_for_all_sixes=dict(sorted(total.items())),
                   cases_by_number_of_surviving_signs=dict(sorted(survival.items())))
    report = dict(points_sha256=sha256(raw).hexdigest(), summary=summary, cases=audits)
    (HERE/'convex-check.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(summary, indent=2))

if __name__ == '__main__':
    main()
