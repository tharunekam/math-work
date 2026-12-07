"""Compare every structural lookup seed against the original edge-update representation."""
import hashlib
import json
import re
import sys
from pathlib import Path

source_path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parents[1] / "finite" / "PhysicalSeedParameters.lean"
source = source_path.read_text()
optional_section = source.split("def optional", 1)[1].split("def forced", 1)[0]
literal_tables = re.findall(r"#\[([^\]]*)\]", optional_section)
assert len(literal_tables) == 2
results = []
for matching in [False, True]:
    n = 6 if matching else 5
    forced = [(0, 1), (2, 3), (4, 5)] if matching else [(0, 1), (1, 2), (3, 4)]
    optional = [tuple(map(int, m)) for m in re.findall(r"\((\d+),(\d+)\)", literal_tables[0 if matching else 1])]
    digest = hashlib.sha256()
    for k in range(1 << len(optional)):
        old = [0] * n
        t = 0
        for j in range(n):
            for i in range(j):
                required = (i, j) in forced
                if required or ((k >> t) & 1):
                    old[i] += 1 << j
                    old[j] += 1 << i
                t += int(not required)
        expected = []
        for i in range(n):
            row = 0
            for j in range(n):
                if i == j:
                    continue
                edge = tuple(sorted((i, j)))
                if edge in forced or (k >> optional.index(edge)) & 1:
                    row += 1 << j
            expected.append(row)
        assert old == expected, (matching, k, old, expected)
        digest.update(bytes(expected))
    results.append({"matching": matching, "sites": n, "words": 1 << len(optional),
                    "row_comparisons": n << len(optional), "sha256_of_all_row_bytes": digest.hexdigest()})
print(json.dumps({"status": "passed", "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
                  "results": results}, indent=2))
