import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("evidence", type=Path)
parser.add_argument("--shard", type=int)
args = parser.parse_args()
root = Path(__file__).resolve().parent
plan = json.loads((root / "gmp-union-plan.json").read_text())
segments = plan["segments"]
assert len(segments) == 21 and plan["uniqueK"] == 1404692710901
files = sorted(args.evidence.rglob("union-*.jsonl"))
records = {}
C = (2**3328+1) // ((2**256+1)*13313*39937)
for file in files:
    for line in file.read_text().splitlines():
        r = json.loads(line)
        i, s, p = r["segment"], r["shard"], r["parts"]
        assert 0 <= i < len(segments) and 0 <= s < p and p == 4
        z = segments[i]
        width = z["hi"] - z["lo"] + 1
        a = z["lo"] + width*s//p
        b = z["lo"] + width*(s+1)//p - 1
        assert (r["lo"], r["hi"], r["mask"]) == (a,b,z["mask"])
        assert (s,i) not in records and 0 < r["candidates"] <= b-a+1
        assert all(a <= k <= b and pow(2,3328,13313+39936*k) == 13312+39936*k for k in r["powerHits"])
        assert [k for k in r["powerHits"] if C % (13313+39936*k) == 0] == r["divisors"]
        assert not r["divisors"]
        records[s,i] = r
shards = [args.shard] if args.shard is not None else list(range(4))
assert set(records) == {(s,i) for s in shards for i in range(len(segments))}
report = {"shards":shards,"rawRecords":len(records),"parameters":sum(x["hi"]-x["lo"]+1 for x in records.values()),"powerTests":sum(x["candidates"] for x in records.values()),"powerHits":sum(len(x["powerHits"]) for x in records.values()),"cofactorDivisors":sum(len(x["divisors"]) for x in records.values()),"complete":len(shards)==4}
if report["complete"]: assert report["parameters"] == plan["uniqueK"]
print("E1052_GMP_UNION_RECEIPT",json.dumps(report,sort_keys=True))
