#!/usr/bin/env python3
"""Scoped source binding and four fixed local-moment checks; no constant scan."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
COMMON = PACKET.parent.parent
EXPECTED_MANIFEST = "432fd309e2107c64cea70c4ca5823c50fa37ff6ac6a313910173bb9a83da1007"
EXPECTED_REPORT = "b25046c9f5cc506765c4e009b90643274f5810bfd029a88858b49b11655c8a9c"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def input_path(relative):
    candidates = [COMMON / relative]
    prefix = "nonnegativity-research/"
    if relative.startswith(prefix):
        candidates.append(COMMON / relative[len(prefix):])
    for path in candidates:
        if path.is_file():
            return path
    raise FileNotFoundError(relative)


assert digest(PACKET / "MANIFEST.json") == EXPECTED_MANIFEST
manifest = json.loads((PACKET / "MANIFEST.json").read_text())
bindings = []
for row in manifest["files"]:
    path = PACKET / row["path"]
    data = path.read_bytes()
    assert len(data) == row["bytes"]
    assert sha256(data).hexdigest() == row["sha256"]
    bindings.append({"path": row["path"], "sha256": row["sha256"]})
for row in manifest["input_bindings"]:
    path = input_path(row["workspace_relative_path"])
    data = path.read_bytes()
    assert len(data) == row["bytes"]
    assert sha256(data).hexdigest() == row["sha256"]
    bindings.append({"path": row["workspace_relative_path"], "sha256": row["sha256"]})
assert digest(PACKET / "POWER_CORRECTION_DONOR_BLOCK.md") == EXPECTED_REPORT


def prime_power_ramanujan(p, exponent, k):
    if exponent == 0:
        return 1
    if k % (p ** exponent) == 0:
        return (p - 1) * p ** (exponent - 1)
    if k % (p ** (exponent - 1)) == 0:
        return -(p ** (exponent - 1))
    return 0


def local_weight(parts, squarefree):
    # Exact reduction for these four tuples only, justified in the review.
    moment = F(1)
    for p in (2, 3, 5, 7):
        maximum = 1 if squarefree or p != 7 else 2
        factor = sum(
            (F(prod(prime_power_ramanujan(p, a, k) for k in parts), p ** a)
             for a in range(maximum + 1)), F(0)
        ) / (1 + F(1, p))
        moment *= factor
    denominator = prod(k ** m * factorial(m) for k, m in Counter(parts).items())
    return moment / denominator


result = json.loads((PACKET / "POWER_DONOR_RESULT.json").read_text())
block = result["actual_predeclared_partition_block"]
source = tuple(block["source_partition"])
sf = local_weight(source, True)
actual = local_weight(source, False)
assert sf == F(block["squarefree_source_weight"])
assert actual == F(block["actual_source_weight"])
assert actual - sf == F(block["source_power_correction"])
donors = []
for row in block["donors"]:
    parts = tuple(row["partition"])
    assert sum(parts) == 77 and len(parts) == 6
    ws = local_weight(parts, True)
    wa = local_weight(parts, False)
    assert wa == ws == F(row["actual_and_squarefree_weight"])
    assert wa / sf == F(row["ratio_to_squarefree_source"])
    donors.append({"a": row["a"], "parts": list(parts),
                   "actual_equals_squarefree": str(wa), "ratio": str(wa / sf)})
loss = F(1, 768)
donor_sum = sum((F(row["actual_equals_squarefree"]) for row in donors), F(0))
assert loss == F(block["explicit_marked_loss_W_over_pplus1_squared"])
assert sf + donor_sum - loss == F(block["squarefree_source_plus_donors_minus_explicit_marked_loss"])
assert actual + donor_sum == F(block["actual_source_plus_donors"])
assert (actual + donor_sum) - (sf + donor_sum - loss) == loss / 49
assert sf + donor_sum - loss > 0

prior_path = input_path("sign-recurrence-review/diagonal-uv-balance/COMPLETED_DEGREE_77_RESULT.json")
prior = json.loads(prior_path.read_text())
forced = [row for row in prior["prime_power_terms"]
          if row["dilation"] == 7 and row["lower_degree"] == 11]
assert len(forced) == 1 and F(forced[0]["conditional_H"]) == F(-1, 12)

output = {
    "status": "PASS_scoped_source_binding_and_four_partition_arithmetic",
    "reviewer": "/root/integrality_review",
    "source_manifest_sha256": EXPECTED_MANIFEST,
    "source_report_sha256": EXPECTED_REPORT,
    "bound_file_count": len(bindings),
    "bindings": bindings,
    "fixed_source_squarefree_weight": str(sf),
    "fixed_source_actual_weight": str(actual),
    "fixed_source_power_correction": str(actual - sf),
    "donors": donors,
    "squarefree_source_plus_donors_minus_loss": str(sf + donor_sum - loss),
    "actual_source_plus_donors": str(actual + donor_sum),
    "balance_difference_loss_over_p_squared": str(loss / 49),
    "negative_family_input": str(F(forced[0]["conditional_H"])),
    "negative_family_argument": "For every integer k>=1, (-1/12)/(8*7^k)=-1/(96*7^k).",
    "author_script_executed": False,
    "A1024_recomputed": False,
    "complete_coefficient_recomputed": False,
    "range_scan": False,
    "kernel_verification_claim": False,
    "contribution_disclosure": [
        "Reviewer contributed the finite positive-constant route.",
        "Reviewer contributed the twin-gap boundary.",
        "Reviewer gave preliminary partition-formula checks.",
        "The independent whole-theorem review is assigned to coordinator_adapter."
    ]
}
destination = HERE / "INTEGRALITY_SCOPED_POWER_DONOR_ARITHMETIC.json"
destination.write_text(json.dumps(output, indent=2) + "\n")
print(json.dumps({"status": output["status"], "bound_files": len(bindings),
                  "fixed_partition_count": 4, "output": destination.name,
                  "sha256": digest(destination)}, indent=2))
