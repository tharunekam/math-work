#!/usr/bin/env python3
"""Independent one-index review: central-coefficient recurrence and literal moments."""

from fractions import Fraction as F
from hashlib import sha256, sha1
from math import factorial
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parent.parent
EXPECTED_MANIFEST = "8ef1f9dbacd6deddbbab1bc3c211080b577b197514cc2a0c0f2355a8bcdc36e2"
EXPECTED_PROOF = "0b7d8028650c33cfcfe148ee4a6520347bcecdc362c3998f2c1a23170d66353b"


def identity(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha256(data).hexdigest(),
            "git_blob_sha1": sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def offcenter_via_central_recurrence(target, v):
    """Compute one target via the differential equation for (1-6t+b*t²)^(-1/2)."""
    b = 9 - 4 * v
    previous, current = 1, 3  # C_0, C_1
    target_c = None
    for r in range(1, target + 1):
        numerator = (6 * r + 3) * current - b * r * previous
        following, remainder = divmod(numerator, r + 1)
        if remainder:
            raise AssertionError("Central coefficient recurrence lost integrality")
        if r == target:
            target_c = current
        previous, current = current, following
    numerator = current - 3 * target_c
    result, remainder = divmod(numerator, 2 * v)
    if remainder:
        raise AssertionError("Offcentral coefficient recurrence lost integrality")
    return result


def main():
    manifest_data = (ROOT / "MANIFEST.json").read_bytes()
    assert sha256(manifest_data).hexdigest() == EXPECTED_MANIFEST
    manifest = json.loads(manifest_data)
    assert manifest["files"]["THREE_SIZE_BLOCK_OBSTRUCTION.md"]["sha256"] == EXPECTED_PROOF
    for name, expected in manifest["files"].items():
        assert identity(ROOT / name) == expected, name
    for name, expected in manifest["frozen_input_sha256"].items():
        assert identity(ROOT.parent / name)["sha256"] == expected, name
    certificate = json.loads((ROOT / "TARGETED_BLOCK_CERTIFICATE.json").read_bytes())
    assert certificate["script_sha256"] == identity(ROOT / "verify_three_size_block.py")["sha256"]
    r = 102
    assert certificate["r"] == r and certificate["n"] == 203 and certificate["delta"] == 101
    plus = offcenter_via_central_recurrence(r, 12)
    minus = offcenter_via_central_recurrence(r, -24)
    assert plus == int(certificate["positive_integer_polynomial_coefficient"])
    assert minus == int(certificate["signed_integer_polynomial_coefficient"])
    combined = 3 * plus + minus
    assert combined == int(certificate["combined_integer_numerator"]) < 0

    # Literal c_d(1), c_d(2), c_d(3), each derivable directly from the four
    # squarefree divisors' defining sums. This does not import author code.
    ramanujan_table = {1: (1, 1, 1), 2: (-1, 1, -1),
                       3: (-1, -1, 2), 6: (1, -1, -2)}
    total = F(0)
    positive = F(0)
    negative = F(0)
    positive_count = negative_count = 0
    shapes = []
    rows = certificate["rows"]
    assert len(rows) == 51
    for c in range(51):
        a, b = c + 1, r - 1 - 2 * c
        assert min(a, b) >= 1
        assert a + b + c == r and a + 2 * b + 3 * c == 203
        moment = sum((F(v1 ** a * v2 ** b * v3 ** c, 2 * d)
                      for d, (v1, v2, v3) in ramanujan_table.items()), F(0))
        contribution = moment / (factorial(a) * 2 ** b * factorial(b) * 3 ** c * factorial(c))
        row = rows[c]
        assert (row["ones"], row["twos"], row["threes"]) == (a, b, c)
        assert F(row["moment"]) == moment and F(row["contribution"]) == contribution
        assert moment == F(3 + (-2) ** c, 12)
        if contribution > 0:
            positive += contribution
            positive_count += 1
        else:
            assert contribution < 0
            negative += contribution
            negative_count += 1
        total += contribution
        shapes.append((a, b, c))
    for c in range(1, 51):
        a, b, c0 = shapes[c]
        assert (a - 1, b + 2, c0 - 1) == shapes[c - 1]
    assert len(set(shapes)) == 51
    scale = 12 * factorial(r) * 6 ** (r - 1)
    assert total == F(combined, scale) == F(certificate["restricted_component_exact"]) < 0
    assert positive < -negative and positive + negative == total
    assert (positive_count, negative_count) == (27, 24)
    assert (positive * scale).denominator == (negative * scale).denominator == 1

    result = {
        "status": "PASS_INDEPENDENT_TARGETED_REPLAY",
        "repository": "tharunekam/open-math-agents",
        "proof_sha256": EXPECTED_PROOF,
        "manifest_sha256": EXPECTED_MANIFEST,
        "author_certificate_sha256": identity(ROOT / "TARGETED_BLOCK_CERTIFICATE.json")["sha256"],
        "reviewer_script_sha256": identity(Path(__file__))["sha256"],
        "target": {"r": 102, "n": 203, "excess": 101, "shapes": 51},
        "new_coefficient_method": "Central-coefficient differential recurrence, then C_(r+1)=3C_r+2vA_r",
        "row_method": "Literal independent Ramanujan value table for d=1,2,3,6 and exact fractions",
        "all_rows_match": True,
        "A_102_12": str(plus),
        "A_102_minus24": str(minus),
        "N_102": str(combined),
        "positive_shapes": positive_count,
        "negative_shapes": negative_count,
        "scaled_positive_mass": str((positive * scale).numerator),
        "scaled_negative_mass": str((negative * scale).numerator),
        "connected_under_stated_move": True,
        "range_scan": False,
        "full_component_computed": False,
        "full_catalogue_computed": False,
        "analytic_theorem_verified_by_this_script": False,
        "lean_invoked": False,
        "author_files_modified": False,
    }
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    output = Path(__file__).resolve().with_name("COORDINATOR_TARGETED_REPLAY.json")
    if output.exists():
        assert output.read_bytes() == raw
    else:
        with output.open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"status": result["status"], "rows": 51,
                      "positive_shapes": positive_count, "negative_shapes": negative_count,
                      "output_sha256": sha256(raw).hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    main()
