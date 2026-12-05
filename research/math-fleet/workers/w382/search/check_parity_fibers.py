"""Check every claimed maximizing witness against the original 1,305 progressions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from parity import bits, linear_progressions, merge


def inspect(path, masks, even_size):
    lines = [list(map(int, l.split())) for l in path.read_text().splitlines()]
    assert [row[0] for row in lines] == masks
    assert len(set(masks)) == len(masks)
    edges = [bits(r) for r in linear_progressions(90)]
    assert len(edges) == 1305
    distribution = Counter()
    total_nodes = 0
    max_total = 0
    best = []
    for even, upper, odd, nodes in lines:
        assert 0 <= even < 1 << 45 and 0 <= odd < 1 << 45
        assert even.bit_count() == even_size and odd.bit_count() == upper
        full = merge(even, odd, 45)
        assert full.bit_count() == even_size + upper
        assert not any(full & edge == edge for edge in edges)
        distribution[upper] += 1
        total_nodes += nodes
        if even_size + upper >= max_total:
            if even_size + upper > max_total:
                best = []
            max_total = even_size + upper
            best.append({"even": even, "odd": odd})
    return {"even_points": even_size, "tested_patterns": len(masks),
            "maximum_odd_points_histogram": dict(sorted(distribution.items())),
            "largest_total": max_total, "maximal_fibers": best,
            "search_nodes": total_nodes, "rows_sha256": sha256(path.read_bytes()).hexdigest(),
            "witness_check": "Every row attained its claimed maximum without any of the 1,305 original progressions.",
            "upper_bound_check": "The C++ exhaustive search computed the fiber maxima; kernel replay is separate."}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("masks", type=Path)
    p.add_argument("maxima", type=Path)
    p.add_argument("even_size", type=int)
    a = p.parse_args()
    print(json.dumps(inspect(a.maxima, [int(s) for s in a.masks.read_text().splitlines()], a.even_size), indent=2))
