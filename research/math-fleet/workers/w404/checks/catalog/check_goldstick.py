"""Independently validate the ten-point unique-four-block coloring certificates."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys


def has_critical_subfamily(lines, large):
    # Every subfamily of minimum degree ten survives deletions of lower-degree lines.
    core = set(lines)
    while True:
        remove = {a for a in core if sum(bool(a & b) for b in core if b != a) < 10}
        if not remove:
            return set(large) <= core
        core.difference_update(remove)


def verify(source):
    raw = Path(source).read_bytes()
    entry = json.loads(raw)["10"]
    rows, colors = entry["R"], entry["C"]
    assert len(rows) == len(colors) == 5250
    counts = Counter()
    conditional = Counter()
    min_colors = 10
    max_colors = 0
    for large, packed in zip(rows, colors):
        sizes = [mask.bit_count() for mask in large]
        if sizes.count(4) != 1 or max(sizes) != 4:
            continue
        assert all(3 <= size <= 4 for size in sizes)
        assert all(0 < mask < (1 << 10) for mask in large)
        assert all((a & b).bit_count() <= 1 for a, b in combinations(large, 2))
        lines = list(large)
        for i in range(10):
            for j in range(i):
                pair = (1 << i) | (1 << j)
                if all(pair & a != pair for a in large):
                    lines.append(pair)
        assert sum(mask.bit_count() * (mask.bit_count() - 1) // 2 for mask in lines) == 45
        value = int(packed, 16)
        assignment = [(value >> (4 * i)) & 15 for i in range(len(lines))]
        assert all(c < 10 for c in assignment)
        for (a, ca), (b, cb) in combinations(zip(lines, assignment), 2):
            assert not (a & b) or ca != cb
        counts["unique_four_block_designs"] += 1
        counts["large_blocks_and_pairs_colored"] += len(lines)
        counts["intersecting_pairs_checked"] += sum(bool(a & b) for a, b in combinations(lines, 2))
        counts["rows_with_at_least_three_large_blocks"] += len(large) >= 3
        used = len(set(assignment))
        min_colors = min(min_colors, used)
        max_colors = max(max_colors, used)
        if len(lines) > 10 and len(large) >= 3 and has_critical_subfamily(lines, large):
            counts["rows_meeting_all_critical_design_hypotheses"] += 1
            conditional[len(large) - 1] += 1
    assert counts["unique_four_block_designs"] > 0
    assert counts["rows_meeting_all_critical_design_hypotheses"] > 0
    return {
        "source": "innov8ion/erdos19-efl-le-ten@84df1a8c96387ae256ca90b2d05c3baf1c9a320a/gen/data10.json",
        "data_sha256": sha256(raw).hexdigest(), "total_source_rows": len(rows),
        "scope": "Independent certificate and critical-subfamily check of the published order-ten archive. Completeness of the catalog is established separately by its original formalization.",
        "counts": dict(counts), "color_counts": [min_colors, max_colors],
        "critical_rows_by_number_of_triples": dict(sorted(conditional.items()))
    }


if __name__ == "__main__":
    print(json.dumps(verify(sys.argv[1]), indent=2))
