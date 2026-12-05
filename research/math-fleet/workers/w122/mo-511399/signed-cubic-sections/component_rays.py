"""Intersect the complete regular-coordinate table with the real and bad-prime components."""
from collections import Counter
import json
from pathlib import Path

from pell_group_sections import add, equal, group, marks_x, torsion

base = Path(__file__).parent
rows = json.loads((base / "regular-short-sections.json").read_text())
results = []
for row in rows:
    i, j, k, e = row["word"]
    point = add(group(i, j, k), torsion[e])
    assert point is not None
    marks = [index for index, x in enumerate(marks_x) if equal(point[0], x)]
    if i == j == k == 0:
        label = "two-torsion"
    elif e in (1, 2):
        label = "bounded real component"
    elif (i+j+k) % 2 == 0:
        label = "nonsingular reduction"
    else:
        label = "marked ray"
    assert bool(marks) == (label == "marked ray")
    results.append(dict(word=row["word"], reason=label, marks=marks))
assert len(rows) == 26
assert sorted(index for result in results for index in result["marks"]) == list(range(6))
rays = [json.loads(line) for line in (base / "pell-multiple-rays.jsonl").read_text().splitlines()]
assert len({tuple(row["word"]) for row in rays}) == len(rays) == 1348
regular = {tuple(r["word"]): r for r in results}
reasons = Counter()
for ray in rays:
    if ray["method"] == "regular short coordinate":
        reasons[regular[tuple(ray["word"])]["reason"]] += 1
    else:
        assert set(ray["exceptional"]) <= {4,47}
        reasons["nonregular, exceptional fibers classified"] += 1
assert reasons["marked ray"] == 6
report = dict(regular_coordinate_counts=dict(Counter(r["reason"] for r in results)),
              all_regular_words=results, primitive_radius_eight_counts=dict(reasons))
print(json.dumps(report, indent=2))
