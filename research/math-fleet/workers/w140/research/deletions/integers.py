"""Realize W140's projective deletion witnesses over the integers and recheck every subset."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json

from search_views import PINS
from projective_seed import POINTS, det, orient
from verify_geometry import verify

here = Path(__file__).resolve().parent


def realize(view):
    mx, my, scale = view["center"]
    selected = view["order"]
    vectors = [(POINTS[i][0] * scale - mx, POINTS[i][1] * scale - my) for i in selected]
    triples = [(a, b, c, orient[selected[a], selected[b], selected[c]] == view["positive_determinant"])
               for a, b, c in combinations(range(15), 3)]
    fx = -1 if view["reverse_order"] else 1
    fy = fx if view["positive_determinant"] else -fx
    normals = [(a, b) for n in range(1, 12) for a in range(-n, n + 1) for b in range(-n, n + 1)
               if max(abs(a), abs(b)) == n and gcd(a, b) == 1]
    normals.append(view["normal"])
    best = None
    for a, b in normals:
        z = [a * x + b * y for x, y in vectors]
        if min(z) <= 0:
            continue
        xs = [Fraction(fx * (a*y-b*x), d) for (x, y), d in zip(vectors, z)]
        if any(x >= y for x, y in zip(xs, xs[1:])):
            continue
        ys = [Fraction(fy, d) for d in z]
        u = [(x-min(xs))/(max(xs)-min(xs)) for x in xs]
        v = [(y-min(ys))/(max(ys)-min(ys)) for y in ys]
        for exponent in range(150):
            extent = int(80 * 1.35**exponent)
            if best and extent >= best[0]:
                break
            points = [(round(x*extent), round(y*extent)) for x, y in zip(u, v)]
            if any(p[0] >= q[0] for p, q in zip(points, points[1:])):
                continue
            if all(det(points[i], points[j], points[k]) * (1 if value else -1) > 0
                   for i, j, k, value in triples):
                best = extent, points
                break
        if best and best[0] < 10000:
            break
    if best is None:
        raise ValueError("Failed to realize the sampled projective order")
    return best[1]


def main():
    views = {int(k): v for k, v in json.loads((here / "views.json").read_bytes()).items()}
    cover = next(group for n in range(1, 5) for group in combinations(views, n)
                 if all(any(mask >> i & 1 for mask in group) for i in range(16)))
    pins = {(a, b, c): t for a, b, c, t in PINS}
    result = []
    receipts = []
    for mask in sorted(cover):
        points = realize(views[mask])
        holes = [h for h in range(16) if mask >> h & 1]
        for h in holes:
            receipts.append(verify({"missing_label": h, "points": points}, pins))
        result.append({"holes": holes, "points": points})
        print(holes, "bound", max(abs(q) for p in points for q in p), flush=True)
    if len({r["missing_label"] for r in receipts}) != 16:
        raise ValueError("At least one missing label was omitted")
    raw = (json.dumps(result, indent=2) + "\n").encode()
    (here / "four-families.json").write_bytes(raw)
    (here / "four-checked.json").write_text(json.dumps({
        "families_sha256": sha256(raw).hexdigest(), "pins": PINS, "checks": receipts,
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
