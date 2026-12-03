"""Independent exact scalar accounting only; never imports a coefficient engine."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
PARENT = PACKET.parent / "complete-mean-operator"
EXPECTED = {
    PACKET / "ENTRYWISE_QUARTER_OBSTRUCTION.md": "e074dc255a2356eb92e1946b24fd0450afb7a12ac52020f477b487cfee96cff5",
    PACKET / "MANIFEST.json": "b6e4cbafbb4585278b65b37342b15383889f45681a853802eec5bdfd58c7d00f",
    PARENT / "FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md": "312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e",
    PARENT / "HALF_POWER_STRESS_RESULT.json": "fdbb6b0ab79d33e5118c0e1a56d93630de5b721819838a2c0c9e51377603f6b7",
    PARENT / "independent_review/ROOT_COMPLETE_OPERATOR_REPLAY.json": "895c8a79ec697ae0a67c81993d02c34ab1408b7fba3dae6dba15096d2a5a4f2f",
    PARENT / "independent_review/ROOT_COMPLETE_OPERATOR_REVIEW.json": "96dba0c34b002db7a1d5992e9f2faf4eb0dbed6c9dc6858e2b7d069bc1b16bc0",
}
for path, digest in EXPECTED.items():
    assert sha256(path.read_bytes()).hexdigest() == digest, path.name
manifest = json.loads((PACKET / "MANIFEST.json").read_bytes())
for item in manifest["files"]:
    data = (PACKET / item["path"]).read_bytes()
    assert len(data) == item["bytes"] and sha256(data).hexdigest() == item["sha256"]
for item in manifest["input_bindings"]:
    assert sha256((PACKET / item["path"]).read_bytes()).hexdigest() == item["sha256"]

# Begin from the separately replayed scalars, not the deduction program.
prior = json.loads((PARENT / "independent_review/ROOT_COMPLETE_OPERATOR_REPLAY.json").read_bytes())
S, T = Q(prior["stress"]["squarefree"]), Q(prior["stress"]["correction"])
old = json.loads((PARENT / "HALF_POWER_STRESS_RESULT.json").read_bytes())
assert S == Q(old["squarefree_gram_entry"]) and T == Q(old["dilation_two_gram_contribution"])
assert S + T == Q(prior["stress"]["complete"]) == Q(old["actual_full_power_gram_entry"])
assert S > 0 > T and S + T > 0

# Separate each exact probability, dilation weight, and short coefficient.
forced_two_probability, power_two_weight = Q(1, 3), Q(1, 2)
odd_g1, odd_g2, odd_g4 = Q(-1), Q(-1, 2), Q(-5, 16)
mean_g51 = T / (forced_two_probability * power_two_weight * (-odd_g2))
mean_g102 = S / odd_g4
A151, A2102 = odd_g1 * mean_g51, odd_g2 * mean_g102
A251, A4102 = odd_g2 * mean_g51, odd_g4 * mean_g102
defect = A2102 - A151 / 4
adjacent_defect = A4102 - A251 / 4
Gamma2102 = A2102 + A151 / 6
Gamma4102 = A4102 - A251 / 6
assert A151 == -12 * T and A2102 == Q(8, 5) * S
assert defect == Q(-2468372886874160914872977199488486448801800134888051335749279776926679,
                  8772283007778131352823139636742473566159054123974495506287948283353497600)
assert defect < 0 and min(A151, A2102, Gamma2102, Gamma4102, adjacent_defect) > 0
assert Gamma4102 == S + T
ratio = mean_g102 / mean_g51
assert Q(2, 5) < ratio < Q(1, 2)
computed = {
    "input_S": S, "input_T": T, "A_1_51": A151, "A_2_102": A2102,
    "A_2_102_minus_A_1_51_over_4": defect,
    "A_4_102_minus_A_2_51_over_4": adjacent_defect,
    "Gamma_2_102": Gamma2102, "Gamma_4_102": Gamma4102,
    "ratio_a102_a51": ratio,
}
author = json.loads((PACKET / "QUARTER_DEDUCTION_RESULT.json").read_bytes())
assert all(value == Q(author[key]) for key, value in computed.items())
record = {
    "verdict": "PASS_exact_independent_scalar_accounting",
    "reviewer": "/root/coordinator_adapter",
    "source_sha256": EXPECTED[PACKET / "ENTRYWISE_QUARTER_OBSTRUCTION.md"],
    "source_manifest_sha256": EXPECTED[PACKET / "MANIFEST.json"],
    "checked_author_files": len(manifest["files"]), "checked_parent_bindings": len(manifest["input_bindings"]),
    "independent_input_replay_sha256": EXPECTED[PARENT / "independent_review/ROOT_COMPLETE_OPERATOR_REPLAY.json"],
    "forced_two_probability": str(forced_two_probability), "power_two_weight": str(power_two_weight),
    "g2_when_two_is_forced": str(-odd_g2), "mean_odd_g51": str(mean_g51), "mean_odd_g102": str(mean_g102),
    "exact_values": {key: str(value) for key, value in computed.items()},
    "all_source_claimed_scalar_values_match": True, "new_coefficient_computation": False,
    "coefficient_engine_imported_or_executed": False, "kernel_scan": False,
    "ordinary_tower_identity_review": "separate source-bound review; not inferred from finite testing",
}
data = (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()
output = HERE / "COORDINATOR_QUARTER_SCALAR_RESULT.json"
if output.exists():
    assert output.read_bytes() == data, "existing frozen result differs"
else:
    with output.open("xb") as handle:
        handle.write(data)
print(json.dumps({"verdict": record["verdict"], "result_sha256": sha256(data).hexdigest(),
                  "no_new_coefficient_computation": True}, indent=2))
