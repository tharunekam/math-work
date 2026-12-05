"""Independently check weighted physical certificates at all 90 original coordinates."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

BANK = ((4, 3), (12, 8), (18, 11), (24, 14))


def physical_rows():
    rows = []
    for width, capacity in BANK:
        for step in range(1, 89 // (width - 1) + 1):
            for start in range(90 - (width - 1) * step):
                points = [start + index * step for index in range(width)]
                if points[-1] >= 45:
                    rows.append((points, capacity))
    return rows


def verify(records, population=21):
    rows = physical_rows()
    totals = Counter()
    denominators = Counter()
    seen = set()
    for mask, tree in records:
        assert type(mask) is int and 0 <= mask < 2**45 and mask not in seen
        seen.add(mask)
        selected = {point for point in range(45) if mask >> point & 1}
        rejected = set(range(45)) - selected
        assert len(selected) == population
        assert all(
            not all(start + offset * step in selected for offset in range(4))
            for step in range(1, 15)
            for start in range(45 - 3 * step)
        )

        def visit(node, yes, no):
            totals["nodes"] += 1
            if node[0] == "s":
                assert len(node) == 4 and type(node[1]) is int and 0 <= node[1] < 45
                site = 45 + node[1]
                assert site not in yes | no
                visit(node[2], yes | {site}, no)
                visit(node[3], yes, no | {site})
                return
            assert len(node) == 3 and node[0] in ("l", "r")
            denominator = node[1]
            assert type(denominator) is int and denominator >= 0
            weights = [(index, 1) for index in node[2]] if node[0] == "l" else node[2]
            coefficients = [0] * 90
            cost = 0
            for index, weight in weights:
                assert type(index) is int and 0 <= index < len(rows)
                assert type(weight) is int and weight > 0
                points, capacity = rows[index]
                cost += capacity * weight
                for point in points:
                    coefficients[point] += weight
                totals["weighted_rows"] += 1
            slack = sum(max(0, denominator - coefficients[i]) for i in range(90) if i not in no)
            bonus = sum(max(0, coefficients[i] - denominator) for i in yes)
            assert cost + slack < denominator * 41 + bonus
            totals["leaves"] += 1
            denominators[denominator] += 1

        visit(tree, selected, rejected)
        totals["profiles"] += 1
    return dict(totals) | {"denominators": dict(sorted(denominators.items()))}


if __name__ == "__main__":
    path = Path(sys.argv[1])
    raw = path.read_bytes()
    records = [json.loads(line) for line in raw.splitlines()]
    result = verify(records)
    result["source_sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(result, indent=2))
