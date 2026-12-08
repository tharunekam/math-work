"""Check the exhaustive rank-21 accounting and the explicit 40-point witness."""
from collections import Counter
from pathlib import Path
import json

here = Path(__file__).resolve().parent
data = json.loads((here / "h1-checked-continuations.json").read_text())
claim = json.loads((here / "h1-complete-summary.json").read_text())
sharp = json.loads((here / "sharpness-40.json").read_text())
rows = data["shards_with_full_search_statistics"]
assert set(rows) == {str(i) for i in range(48)}
assert not data["legacy_digest_only"] and not data["remaining_shard_ids"]
counts, totals = Counter(), Counter()
for i in range(48):
    s = rows[str(i)]
    parity = int(i >= 32)
    lo = (i - 32 * parity) * 2**18
    assert (s["parity"], s["seedFrom"], s["seedUntil"]) == (parity, lo, lo + 2**18)
    assert s["seen"] == sum(v["seen"] for v in s["bySuffixRank"].values())
    for rank, v in s["bySuffixRank"].items():
        rank = int(rank)
        assert 8 <= rank <= 14
        assert v["checked"] == (v["seen"] if rank < 13 else 0)
        counts[rank] += v["seen"]
        for k in ("checked", "nodes", "packing", "capacity"):
            totals[k] += v[k]
assert dict(sorted(counts.items())) == {
    int(k): v for k, v in claim["boards_by_population_of_final_23_sites"].items()
}
assert totals == Counter(claim["lower_suffix_ranks_8_to_12"])
assert totals["checked"] + counts[13] + counts[14] == sum(counts.values()) == 8_281_508
assert (counts[13], counts[14]) == (275_020, 3_563)
assert (totals["nodes"], totals["packing"], totals["capacity"]) == (753_738_480, 93_027_632, 287_938_606)

points = sharp["points"]
chosen = set(points)
assert len(points) == len(chosen) == 40 and all(1 <= i <= 90 for i in chosen)
assert sum(i <= 45 for i in chosen) == 23
checked = 0
for gap in range(1, 30):
    for start in range(1, 91 - 3 * gap):
        checked += 1
        assert not all(start + pos * gap in chosen for pos in range(4))
assert checked == sharp["physical_progressions_checked"] == 1305
print(f"Rank 21: {sum(counts.values())} boards; {totals['nodes']} lower-rank nodes.")
print(f"Lower bound: {len(chosen)} distinct points; all {checked} physical progressions absent.")
