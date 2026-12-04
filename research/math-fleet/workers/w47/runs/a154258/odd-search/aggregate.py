"""Validate and total the eighteen parity-specific range receipts."""
from pathlib import Path
import json

base = Path(__file__).resolve().parent
count = {}
for parity in ("odd", "even"):
    totals = dict(count=0, small_shift_hits=0, large_shift_hits=0, uncovered=0, segments=0)
    end = 10_000_000_000
    for high in range(20, 101, 10):
        item = dict(term.split("=") for term in (base / f"{parity}-{high}b.txt").read_text().split())
        assert item["parity"] == parity
        low = int(item["low"])
        assert low == end + 1
        end = int(item["high"])
        assert end == high * 1_000_000_000
        n = int(item[f"{parity}_count"])
        assert 2 * n == end - low + 1
        assert n == sum(int(item[k]) for k in ("small_shift_hits", "large_shift_hits", "uncovered"))
        totals["count"] += n
        for k in ("small_shift_hits", "large_shift_hits", "uncovered", "segments"):
            totals[k] += int(item[k])
    assert totals["count"] == 45_000_000_000 and totals["uncovered"] == 0
    count[parity] = totals
print(json.dumps(dict(low=10_000_000_001, high=100_000_000_000, by_parity=count), indent=2))
