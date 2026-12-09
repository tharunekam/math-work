"""Recount every W854 rank directly from primes and compare both literal Lean trajectories."""
from bisect import bisect_right
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import re
import sys
import time

root = Path(sys.argv[1])
manifest = Path(sys.argv[2])
data = json.loads(manifest.read_text())
started = time.monotonic()
cap = 1748116320732
queries = set()
rows_by_slope = {}
for slope_text, rows in data["rows"].items():
    slope = int(slope_text)
    suffix = "H1" if slope == 19 else "H2"
    pattern = "OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1." + suffix + ".lean"
    leaf = root / "proofs" / pattern
    source = leaf.read_text()
    match = re.search(r"def values" + slope_text + r" : List ℕ := \[([0-9,\s]+)\]", source)
    values = [int(item) for item in match.group(1).split(",")]
    assert values == [row["next"] for row in rows]
    assert (len(rows), values[-1]) == ((234, 13035617) if slope == 18 else (231, 30841311))
    advertised = re.findall(r"theorem rank(\d+) : Nat\.primeCounting' (\d+) = (\d+) :=", source)
    assert [(int(i), int(x), int(rank)) for i, x, rank in advertised] == [
        (row["iteration"], row["argument"], row["rank"]) for row in rows]
    rank_list = re.search(r"def ranks" + slope_text + r" : List \(ℕ × ℕ\) := \[([0-9,()\s]+)\]", source)
    parsed_pairs = [(int(x), int(k)) for x, k in re.findall(r"\((\d+),\s*(\d+)\)", rank_list.group(1))]
    assert parsed_pairs == [(row["argument"], row["rank"]) for row in rows]
    assert rows[0]["a"] == 1
    for i, row in enumerate(rows):
        assert row["iteration"] == i + 1
        assert row["a"] == (1 if i == 0 else values[i - 1])
        assert row["argument"] == slope * (row["a"] + 1322164) - 20868473
        assert row["pi_inclusive_endpoint"] == row["argument"] - 1
        queries.add(row["pi_inclusive_endpoint"])
    queries.add(slope * (values[-1] + 1322164) - 20868473 - 1)
    rows_by_slope[slope] = (leaf, rows)

# Count odd primes in disjoint blocks. The recorded pi(x) includes 2.
ordered = sorted(queries)
maximum = ordered[-1]
small = bytearray(b"\x01") * (isqrt(maximum) + 1)
small[0:2] = b"\x00\x00"
for p in range(2, isqrt(len(small)-1)+1):
    if small[p]:
        small[p*p::p] = bytes((len(small) - 1 - p*p) // p + 1)
odd_primes = [p for p in range(3, len(small), 2) if small[p]]
pending = 0
total = 1
ranks = {}
block_odds = 1 << 19
for low in range(3, maximum + 1, 2*block_odds):
    high = min(maximum, low + 2*block_odds - 1)
    length = (high - low) // 2 + 1
    sieve = bytearray(b"\x01") * length
    for p in odd_primes:
        if p*p > high:
            break
        first = max(p*p, ((low + p - 1) // p)*p)
        if first % 2 == 0:
            first += p
        if first <= high:
            index = (first - low)//2
            sieve[index::p] = bytes((length - 1 - index)//p + 1)
    stop = bisect_right(ordered, high)
    cursor = 0
    while pending < stop:
        x = ordered[pending]
        index = (x - low)//2 + 1
        total += sieve.count(1, cursor, index)
        cursor = index
        ranks[x] = total
        pending += 1
    total += sieve.count(1, cursor)
assert pending == len(ordered)

info = {}
for slope, (leaf, rows) in rows_by_slope.items():
    for row in rows:
        calculated = ranks[row["pi_inclusive_endpoint"]]
        assert calculated == row["rank"]
        assert row["next"] == max(row["a"], min(cap, calculated + 1))
    last = rows[-1]["next"]
    end = slope * (last + 1322164) - 20868473 - 1
    following_rank = ranks[end]
    following = max(last, min(cap, following_rank + 1))
    info[slope] = {"literal_source": str(leaf.relative_to(root)), "source_sha256": sha256(leaf.read_bytes()).hexdigest(),
                   "transitions": len(rows), "last": last, "following_pi_argument_inclusive": end,
                   "following_pi": following_rank, "following_value": following, "fixed": following == last}
report = {"method":"independent inclusive prime counts by an odd-only segmented sieve of Eratosthenes",
          "manifest_sha256":sha256(manifest.read_bytes()).hexdigest(),"largest_sieved_endpoint":maximum,
          "distinct_queries":len(ordered),"checked_transitions":sum(len(v[1]) for v in rows_by_slope.values()),
          "slopes":info,"elapsed_seconds":time.monotonic()-started}
print(json.dumps(report,indent=2))
