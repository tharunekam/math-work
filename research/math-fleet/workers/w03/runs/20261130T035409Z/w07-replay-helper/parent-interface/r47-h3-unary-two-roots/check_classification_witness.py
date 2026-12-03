#!/usr/bin/env python3
"""One fixed witness and exact input bindings; no exponent or chain search."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = {
    "../r47-h3-ordinary/FOREST_CONSEQUENCES.md": "f7921962890f98dfecfe2d107330e5832f278165ba8b7e9aa51032d3cce3d5d7",
    "../r47-h3-ordinary/FOREST_WITNESS_RESULT.json": "ef9cb614373afe79456f82bf9d933e9e33e027608ff2f3757f2ba79179efd05f",
    "../r47-h3-ordinary/MANIFEST.json": "569789ca66548ab13b0df2cc50e1ef56d9f4e484ced1d3351f26398908433cf4",
    "../r47-parent/REGISTERED_PARENT.lean": "33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb",
}
for name, digest in INPUTS.items():
    if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != digest:
        raise ValueError("input binding changed: " + name)
witness = json.loads((HERE / "../r47-h3-ordinary/FOREST_WITNESS_RESULT.json").read_text())
assert witness["c"] == 1 and witness["a"] == 6
assert witness["pivots"] == [13, 7, 5, 3]
assert witness["children"] == {"13": [7], "7": [], "5": [3], "3": []}
assert witness["states"][3][0] == 96 and witness["states"][7][0] == 128
assert witness["normalized_product"] == "65/128"
rows = []
for h, t, leaf, root in ((1, 2, 3, 5), (1, 3, 7, 13)):
    assert leaf == 2**t - 1 and root == 2**(h+t) - 2**(h+1) + 1
    ratio = Fraction(leaf, leaf+1) * Fraction(root, root+1)
    assert ratio == Fraction(root, 2**(h+t))
    rows.append({"height": h, "leaf_label": t, "leaf": leaf, "root": root,
                 "budget": h+t, "ratio": str(ratio)})
assert Fraction(33, 64) < Fraction(9, 16)
assert 5 * 13 == 2**6 + 1 and 3 + 4 == 6 + 1
assert 2**(1+1) * (2**(3-1) - 5) == -4
assert Fraction(5, 8) * Fraction(13, 16) == Fraction(65, 128)
result = {"status": "PASS_PREDETERMINED_WITNESS_AND_BINDINGS", "inputs": INPUTS,
    "chains": rows, "global_ratio": "65/128", "contradiction_gap": "3/64",
    "restricted_sharp_bound": 5, "universal_proof": "TWO_ROOT_UNARY_CLASSIFICATION.md",
    "unrestricted_H3_proved": False, "exponent_or_chain_scan": False,
    "native_verification": False, "remote_access": False, "target_claim": False}
(HERE / "CLASSIFICATION_WITNESS_RESULT.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": result["status"], "input_count": len(INPUTS), "fixed_witness_count": 1}))
