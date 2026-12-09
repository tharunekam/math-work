"""Check logged coverage of the 257 progression, including the level-four controls."""
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
control = [int(row.split()[2]) for row in (HERE / "control.log").read_text().splitlines()
           if row.startswith("HIT ")]
expected = [193, 1601, 12097, 15377, 165553]
assert sorted(control) == expected
assert all(pow(257, 8, q) == q-1 for q in expected)
assert 2 * prod(expected) == 257**8+1

next_k = 1
tests = 0
hits = []
pending_hits = []
for filename in sys.argv[1:]:
    for line in Path(filename).read_text().splitlines():
        parts = line.split()
        if parts[0] == "HIT":
            _, k, q = parts
            k, q = int(k), int(q)
            assert q == 1 + (k << 20) and pow(257, 1 << 19, q) == q-1
            pending_hits.append((k, q))
            continue
        label, begin, end, tested, count, flagged, matches = parts
        begin, end, count, matches = map(int, (begin, end, count, matches))
        assert (label, tested, flagged) == ("RANGE", "TESTED", "HITS")
        assert begin == next_k and end >= begin and 0 <= count <= end-begin+1
        assert matches == len(pending_hits) and all(begin <= k <= end for k, q in pending_hits)
        hits.extend(pending_hits)
        pending_hits = []
        next_k = end + 1
        tests += count
assert not pending_hits and next_k == (1 << 34) + 1
print(json.dumps({"base": 257, "exponent": 1 << 19, "first_k": 1, "last_k": next_k-1,
                  "last_q": 1 + ((next_k-1) << 20), "modular_tests": tests,
                  "modular_hits": hits, "control_factors": control}, indent=2))
