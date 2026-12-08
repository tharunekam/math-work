"""Combine all 100 positive-witness shards and verify the complementary witnesses."""
from pathlib import Path
import hashlib
import json

base = Path("pure-output")
rows, exceptions, shifted = [], [], []
offset_counts = {}
for i in range(100):
    entry = json.loads((base/f"shard-{i}.json").read_bytes())
    extra = json.loads((base/f"shifted-{i}.json").read_bytes())
    assert len(entry["missing"]) == len(extra) and all(extra)
    for k, witness in zip(entry["missing"], extra):
        assert witness["k"] == k
        if k == 0:
            assert witness == {"k": 0, "unit": True}
            exceptions.append(k)
            continue
        s, d = witness["s"], witness["d"]
        p = 278460*k + 1
        assert min(s,d) > 0 and (s*p+1)%d == 0 and (d+1)%(5*s) == 0
        F = witness["offset"]
        offset_counts[F] = offset_counts.get(F, 0) + 1
        shifted.append(witness)
    rows.append(dict(entry, shifted=extra))
result = {
    "bound": 10**19,
    "canonicalParentBlob": "2150a04f5e8de94335121fa6b1e97b2f2e2515d3",
    "indicesPassingAllMasks": sum(x["candidates"] for x in rows),
    "smallPositive": sum(x["fast"] for x in rows),
    "widePositive": sum(x["wide"] for x in rows),
    "shiftedPositive": len(shifted),
    "uniqueExceptions": exceptions,
    "maximumShiftedOffset": max(offset_counts),
    "offsetCounts": offset_counts,
    "shards": rows,
}
assert result["indicesPassingAllMasks"] == result["smallPositive"] + result["widePositive"] + len(shifted) + 1
assert exceptions == [0]
out = Path("pure-nested-full.json")
out.write_text(json.dumps(result, indent=2)+"\n")
print(result["indicesPassingAllMasks"], result["smallPositive"], result["widePositive"], len(shifted))
print(hashlib.sha256(out.read_bytes()).hexdigest())
