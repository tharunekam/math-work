#!/usr/bin/env python3
"""Exact scalar deduction from the frozen, independently replayed (4,102) entry."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
INPUT = HERE.parent / "complete-mean-operator"
EXPECTED = {
    "FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md":
        "312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e",
    "HALF_POWER_STRESS_RESULT.json":
        "fdbb6b0ab79d33e5118c0e1a56d93630de5b721819838a2c0c9e51377603f6b7",
    "independent_review/ROOT_COMPLETE_OPERATOR_REPLAY.json":
        "895c8a79ec697ae0a67c81993d02c34ab1408b7fba3dae6dba15096d2a5a4f2f",
    "independent_review/ROOT_COMPLETE_OPERATOR_REVIEW.json":
        "96dba0c34b002db7a1d5992e9f2faf4eb0dbed6c9dc6858e2b7d069bc1b16bc0",
}
bindings = []
for name, expected in EXPECTED.items():
    data = (INPUT / name).read_bytes()
    assert sha256(data).hexdigest() == expected
    bindings.append({"path": "../complete-mean-operator/" + name,
                     "sha256": expected})

author = json.loads((INPUT / "HALF_POWER_STRESS_RESULT.json").read_text())
independent = json.loads(
    (INPUT / "independent_review/ROOT_COMPLETE_OPERATOR_REPLAY.json").read_text()
)
S = F(author["squarefree_gram_entry"])
T = F(author["dilation_two_gram_contribution"])
assert S == F(independent["stress"]["squarefree"])
assert T == F(independent["stress"]["correction"])
assert S + T == F(author["actual_full_power_gram_entry"])
assert S > 0 and T < 0 and S + T > 0

A151 = -12 * T
A2102 = F(8, 5) * S
defect = A2102 - A151 / 4
expected_defect = F(
    -2468372886874160914872977199488486448801800134888051335749279776926679,
    8772283007778131352823139636742473566159054123974495506287948283353497600,
)
assert defect == expected_defect < 0
assert A151 > 0 and A2102 > 0

adjacent_unequal_valuation_defect = S + F(3, 2) * T
completed_Gamma2102 = F(8, 5) * S - 2 * T
assert adjacent_unequal_valuation_defect > 0
assert completed_Gamma2102 > 0
ratio_a102_a51 = 2 * A2102 / A151
assert F(2, 5) < ratio_a102_a51 < F(1, 2)

result = {
    "status": "PASS_exact_scalar_deduction",
    "repository": "tharunekam/open-math-agents",
    "input_bindings": bindings,
    "input_S": str(S),
    "input_T": str(T),
    "A_1_51": str(A151),
    "A_2_102": str(A2102),
    "A_2_102_minus_A_1_51_over_4": str(defect),
    "refuted_index_pair": [1, 51],
    "refuted_pair_two_adic_valuations": [0, 0],
    "both_compared_entries_positive": True,
    "A_4_102_minus_A_2_51_over_4": str(adjacent_unequal_valuation_defect),
    "Gamma_2_102": str(completed_Gamma2102),
    "Gamma_4_102": str(S + T),
    "ratio_a102_a51": str(ratio_a102_a51),
    "ratio_interval": "2/5 < a_102/a_51 < 1/2",
    "new_coefficient_computation": False,
    "new_kernel_entry_computation": False,
    "coefficient_engine_imported_or_executed": False,
    "range_scan": False,
    "A_entry_negativity_claim": False,
    "Gamma_entry_negativity_claim": False,
    "unequal_valuation_quarter_condition_refuted": False,
    "full_coefficient_sign_claim": False,
    "lean_claim": False,
    "contribution_disclosure":
        "Root checked the structural S,T conversion before freeze; that exchange is contributory."
}
destination = HERE / "QUARTER_DEDUCTION_RESULT.json"
destination.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": result["status"],
                  "quarter_defect": str(defect),
                  "no_new_coefficient_computation": True,
                  "result_sha256": sha256(destination.read_bytes()).hexdigest()},
                 indent=2))
