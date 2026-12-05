"""Independently validate saved tetrahedron-free families and the five-vertex seeding bound."""
import argparse
import gzip
import hashlib
import json
import re
from functools import lru_cache
from itertools import combinations
from pathlib import Path


@lru_cache(maxsize=None)
def faces(n):
    triples = list(combinations(range(n), 3))
    slots = {edge: i for i, edge in enumerate(triples)}
    masks = [sum(1 << slots[edge] for edge in combinations(vertices, 3))
             for vertices in combinations(range(n), 4)]
    return len(triples), masks


def is_free(mask, tetrahedra):
    return all(mask & four != four for four in tetrahedra)


def verify(paths):
    length, tetrahedra = faces(5)
    hist = [0] * (length + 1)
    for mask in range(1 << length):
        if is_free(mask, tetrahedra):
            hist[mask.bit_count()] += 1
    assert max(i for i, count in enumerate(hist) if count) == 7
    reports = []
    for path in paths:
        packed = path.read_bytes()
        records = json.loads(gzip.decompress(packed))
        checked = {}
        for key, rows in sorted(records.items()):
            match = re.fullmatch(r"s([0-9]+)e([0-9]+)", key)
            assert match is not None, key
            n, edges = map(int, match.groups())
            length, tetrahedra = faces(n)
            assert len(set(rows)) == len(rows), (key, "duplicate labeled mask")
            for row in rows:
                assert len(row) == length and set(row) <= {"0", "1"}, key
                mask = int(row[::-1], 2)
                assert mask.bit_count() == edges and is_free(mask, tetrahedra), key
            checked[key] = len(rows)
        reports.append({"file": path.name, "sha256": hashlib.sha256(packed).hexdigest(),
                        "classes_listed": checked})
    return {"base_n5_masks_checked": 1 << faces(5)[0], "base_n5_histogram": hist,
            "archives": reports,
            "scope": "Verifies cardinality and tetrahedron-freeness of every listed labeled representative. Orbit completeness requires the separate extension and relabeling checks."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archives", type=Path, nargs="+")
    print(json.dumps(verify(parser.parse_args().archives), indent=2))
