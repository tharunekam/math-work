"""Compare all nineteen strengthened-case regions against a second physical partition algorithm."""
import hashlib
import json
import sys
from pathlib import Path

from partition_marked_budget import partition


def canonical_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def verify(worker, folder):
    expected = json.loads((worker / "checker/growth-geometric-evidence.json").read_bytes())
    plans = json.loads((worker / "checker/growth-geometric-plans.json").read_bytes())
    output = []
    for row in expected:
        distance = row["distance"]
        graph = json.loads((folder / f"distance-{distance}.json").read_bytes())
        actual = partition(graph, 1200)
        encoded = canonical_bytes(actual)
        digest = hashlib.sha256(encoded).hexdigest()
        if encoded != canonical_bytes(plans[str(distance)]) or digest != row["plan_sha256"]:
            raise ValueError(f"two geometric partitions disagree at distance {distance}")
        if (actual["rows"] != row["rows"] or actual["maximum"] != row["maximum"] or
                sum(leaf["active"] for leaf in actual["leaves"]) != row["occurrences"]):
            raise ValueError("independent case counts disagree")
        output.append({"distance": distance, "sha256": digest, "leaves": len(actual["leaves"]),
                       "maximum": actual["maximum"], "rows": actual["rows"]})
    if sum(r["rows"] for r in output) != 12272 or sum(r["leaves"] for r in output) != 19:
        raise ValueError("the complete strengthened proof family is missing")
    (folder / "plans.json").write_bytes(canonical_bytes(output))
    print("W402_GROWTH_PARTITIONS " + json.dumps(output), flush=True)


if __name__ == "__main__":
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
