"""Finish the finite residual orders in the all-orders two-polygon theorem."""
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "dihedral"))
import two_rings as engine


def trial(n):
    target = n
    counts = Counter()
    minimum = None
    unresolved = []
    for shift in (0, 1):
        if engine.shared_diameter(n, n, shift):
            counts["shift_origin_triple"] += 1
            continue
        cosines = [engine.trig_cos(j, n) for j in range(shift, n + 1, 2)]
        for kind, i, j, radius in engine.radius_candidates(n, n, shift):
            if radius.b <= 0 or radius.a >= 1:
                continue
            assert 0 < radius.a and radius.b < 1
            counts[kind] += 1
            chords = engine.chord_palette(n)
            square = radius * radius
            values = [*chords, *(square * b for b in chords),
                      *(1 + square - 2 * radius * c for c in cosines)]
            bound = engine.distinct_lb(values)
            minimum = bound if minimum is None else min(minimum, bound)
            if bound < target:
                unresolved.append([shift, kind, i, j, bound])
    return {"order": n, "counts": dict(counts),
            "minimum_certified_distances": minimum, "unresolved": unresolved}


if __name__ == "__main__":
    rows = [trial(n) for n in range(65, 72)]
    assert not any(row["unresolved"] for row in rows)
    print(json.dumps({"precision": engine.iv.dps,
                      "engine_sha256": hashlib.sha256(Path(engine.__file__).read_bytes()).hexdigest(),
                      "rows": rows}, indent=2))
