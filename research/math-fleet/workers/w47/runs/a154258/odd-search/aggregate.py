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
baseline = {}
for parity in ("odd", "even"):
    r = dict(term.split("=") for term in (base / f"baseline-{parity}-10b.txt").read_text().split())
    assert r["parity"] == parity and int(r["low"]) == 5 and int(r["high"]) == 10_000_000_000
    assert int(r["uncovered"]) == 0
    n = int(r[f"{parity}_count"])
    assert n == 4_999_999_998 == int(r["large_shift_hits"]) + int(r["small_shift_hits"])
    baseline[parity] = n
total = sum(baseline.values()) + sum(v["count"] for v in count.values())
assert total == 100_000_000_000 - 5 + 1
print(json.dumps(dict(low=5, high=100_000_000_000, count=total, uncovered=0,
                      baseline_through_10b=baseline, above_10b_by_parity=count), indent=2))
