"""Replay the original P4, P5, P12, P25, P34, P41, P48 source ledger against its immutable checkout."""
import json, sys
from pathlib import Path
D = json.loads(Path(__file__).with_name("original-cancelled-4-5-12-25-34-41-48.json").read_text())
root = Path(sys.argv[1]); M = json.loads((root / D["original_manifest"]).read_text())["lanes"]
T = [tuple(map(int, z.split())) for z in (root / D["independent_key_counts"]).read_text().splitlines()]
assert all(x[0] == i for i, x in enumerate(T))
assert set(D["actual_cancelled_lanes"]) - set(D["previously_accounted_lanes"]) == {4, 5, 12, 25, 34, 41, 48}
assert {x["lane"] for x in D["rows"]} == {4, 5, 12, 25, 34, 41, 48}
words = nodes = nonempty = units = oversized = 0
for x in D["rows"]:
    r = M[x["lane"]]; assert r == x["original_manifest_row"]
    assert x["step_status"] == "cancelled" and x["certificate_uploads"] == ["skipped"] * 2
    lo = r["first"]; t = T[lo:r["stop"]]
    assert (sum(z[1] for z in t), sum(z[2] for z in t), sum(z[1] > 0 for z in t)) == (r["expected_words"], r["front_nodes"], r["nonempty_keys"])
    nonempty += r["nonempty_keys"]
    for p in x["proposed_contiguous_units"]:
        assert lo == p["first"] < p["stop"] <= r["stop"]
        z = T[lo:p["stop"]]; lo = p["stop"]
        assert p["words"] == sum(k[1] for k in z) and p["front_nodes"] == sum(k[2] for k in z)
        if p["words"] > 12000 or p["front_nodes"] > 600000:
            assert len(z) == 1; oversized += 1
        words += p["words"]; nodes += p["front_nodes"]; units += 1
    assert lo == r["stop"]
assert D["totals"] == dict(expected_words=words,front_nodes=nodes,nonempty_keys=nonempty,source_units=units,oversized_single_keys=oversized)
print(D["totals"])
