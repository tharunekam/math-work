"""Verify every prefix capacity in the complementary half-trace construction."""
import hashlib
import itertools
import json
import math
from pathlib import Path


def audit(t):
    k = 2 * t + 1
    m = 2 * t
    whole = (1 << m) - 1
    representatives = [s for s in range(1 << m) if s & 1 and s.bit_count() == t]
    label_count = math.comb(k, t)
    counts = [0] * (1 << m)
    degree = [0] * m
    capacity = len(representatives) * label_count
    assert 2 * capacity == math.comb(m, t) * label_count
    changes = 0
    for size in range(m + 1):
        assert 1 + math.comb(size, t) * label_count <= math.comb(k + size, size)
    for D, (label, representative) in enumerate(itertools.product(range(label_count), representatives), 1):
        for shadow in (representative, whole ^ representative):
            assert shadow.bit_count() == t
            for x in range(m):
                degree[x] += int(bool(shadow & (1 << x)))
            free = whole ^ shadow
            lower = free
            while True:
                mask = shadow | lower
                counts[mask] += 1
                changes += 1
                size = mask.bit_count()
                assert counts[mask] <= math.comb(size, t) * label_count
                assert 1 + counts[mask] <= math.comb(k + size, size)
                if lower == 0:
                    break
                lower = (lower - 1) & free
        assert counts[whole] == 2 * D
        assert all(x == D for x in degree)
    assert counts == [math.comb(mask.bit_count(), t) * label_count for mask in range(1 << m)]
    canonical = json.dumps(counts, separators=(",", ":")).encode("ascii")
    return dict(t=t, k=k, middle_layer=math.comb(m,t), label_count=label_count, capacity=capacity,
                prefixes_including_zero=capacity+1, face_increments=changes,
                final_face_table_sha256=hashlib.sha256(canonical).hexdigest())


if __name__ == "__main__":
    rows = [audit(t) for t in range(1,6)]
    report = dict(rows=rows, total_prefixes=sum(r["prefixes_including_zero"] for r in rows),
                  face_increments=sum(r["face_increments"] for r in rows))
    print(json.dumps(report, indent=2))
