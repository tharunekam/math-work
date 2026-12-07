"""Check fixed nonnegative weights against every arithmetic incidence mask."""
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

root = Path(__file__).resolve().parent
exe = Path(sys.argv[1]).resolve()
weights = json.loads((root / "weights.json").read_text())
small = {5, 7, 11, 13, 17, 19}
records = []
for radius in sorted({row["r"] for row in weights}):
    lines = subprocess.check_output([str(exe), str(radius)], text=True).splitlines()
    labels = lines[0].split()
    assert labels[0] == "words" and len(labels[1:]) == len(set(labels[1:]))
    words = labels[1:]
    domains = {}
    for line in lines[1:]:
        modulus, mask = map(int, line.split())
        domains.setdefault(modulus, []).append(mask)
    for packet in [x for x in weights if x["r"] == radius]:
        scope = packet["scope"]
        if scope == "all_odd":
            exact = {3, 9} | small
        elif scope == "all_n_at_least_5":
            exact = {6, 8, 9} | small
        elif scope == "odd_n_at_least_7":
            exact = {9, 15, 25} | (small - {5})
        else:
            raise ValueError(scope)
        assert all(-m in domains for m in exact)
        masks = set(domains[0])
        for p, data in domains.items():
            if p > 19 or -p in exact:
                masks.update(data)
        assert set(packet["weights"]) <= set(words)
        coeff = [packet["weights"].get(w, 0) for w in words]
        assert all(isinstance(i, int) and i >= 0 for i in coeff)
        degree = sum(coeff)
        maximal = max(sum(z for j, z in enumerate(coeff) if mask >> j & 1) for mask in masks)
        assert (degree, maximal, degree - maximal) == (packet["degree"], packet["planar"], packet["offplane"])
        records.append({"radius": radius, "scope": scope, "distinct_upper_masks": len(masks),
                        "total_weight": degree, "maximum_planar_weight_checked": maximal,
                        "offplane_fraction": str(Fraction(degree - maximal, degree))})
print(json.dumps(records, indent=2))
