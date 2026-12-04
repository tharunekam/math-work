#!/usr/bin/env python3
"""Check the complete q7841 helper and all dependencies, without certifying H1."""
import importlib.util
import json
from pathlib import Path
import re
import sys


def load_helpers():
    path = Path(__file__).resolve().with_name("helper_verify.py")
    spec = importlib.util.spec_from_file_location("w35_shared_helper_verify", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


H = load_helpers()
V = H.V
CHAIN_ROOT = V.WORKER + "chain7841/"
REQUIRED_MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1"
WORKFLOW = ".github/workflows/math-fleet-w35-q7841-check.yml"

DECLARATIONS = ["OMA.W35." + name for name in (
    "w35_weighted_abund", "w35_master5_even", "w35_fin32", "w35_q7841_five_and_lower",
    "w35_extra_five_forbidden", "w35_finite_conditions", "w35_lift_finite_conditions",
)] + ["OMA.W35.w35_q7841_node_" + str(i) for i in range(54, -1, -1)] + [
    "OMA.W35.w35_q7841_core", "OMA.W35.w35_k_q7841", "OMA.W35.not_dvd_7841",
]

# Fixed external interfaces. Each bare @constant must inhabit the full type
# directly; guards do not apply tactics or transform hypotheses/conclusions.
EXPECTED_TYPES = {
    "OMA.W35.w35_k_q7841": """∀ {m : _root_.Nat} {P : _root_.Finset _root_.Nat}
    (hP : ∀ p ∈ P, _root_.Nat.Prime p ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1), _root_.False""",
    "OMA.W35.not_dvd_7841": """∀ {n : _root_.Nat}
    (h : _root_.Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, _root_.Nat.Prime p ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : _root_.Nat.factorization n 5 = 4)
    (h4 : _root_.padicValNat 2 n % 4 = 2),
    ¬ 7841 ∣ _root_.padicValNat 2 n""",
}
EXPECTED_TYPES_SHA256 = V.sha256(json.dumps(
    EXPECTED_TYPES, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode())


def validate_packet(packet):
    V.require(packet.get("schema_version") == 1 and packet.get("scope") == "q7841_helper_validation_only",
              "wrong q7841 packet format")
    V.require(packet.get("official_checked") is False and packet.get("target_complete") is False,
              "one exponent helper must not claim official checking or complete H1")
    V.require(packet.get("target_id") == H.TARGET, "wrong q7841 research context")
    V.require(packet.get("checker_commit") == V.CHECKER and packet.get("formal_commit") == V.FORMAL,
              "q7841 packet has different pins")
    helpers = packet["helpers"]
    V.require(isinstance(helpers, list) and len(helpers) == 1, "expected exactly the q7841 helper")
    item = helpers[0]
    V.require(item["q"] == 7841, "wrong exponent helper identity")
    V.require(item["source"] == CHAIN_ROOT + "Chain7841.lean", "unexpected q7841 source path")
    V.require(re.fullmatch(r"[0-9a-f]{64}", item["sha256"]) is not None, "invalid q7841 source hash")
    V.require(item["required_module"] == REQUIRED_MODULE, "unexpected q7841 ancestor")
    V.require(item["declarations"] == DECLARATIONS, "wrong q7841 theorem identities or audit coverage")
    V.require(item["balance_theorem"] == "OMA.W35.w35_k_q7841", "wrong balance theorem")
    V.require(item["wrapper_theorem"] == "OMA.W35.not_dvd_7841", "wrong n-level wrapper")
    V.require(item["expected_types_sha256"] == EXPECTED_TYPES_SHA256,
              "q7841 packet disagrees with independently fixed expected types")
    V.require(item["signature_policy"] == "direct_full_forall_type_ascription",
              "unexpected q7841 signature policy")
    return helpers


def inspect_q7841(source, item):
    module, declarations = H.inspect_theorem_source(source)
    V.require(module == REQUIRED_MODULE and declarations == DECLARATIONS,
              "q7841 source must declare exactly the 65 audited theorems")
    return module, declarations


def signature_guards():
    return "\n".join("example : " + expected + " :=\n  @_root_." + theorem + "\n"
                     for theorem, expected in EXPECTED_TYPES.items())


def staged_q7841(source, item):
    text = source.rstrip() + "\n\n" + signature_guards()
    return H.append_axiom_audit(text, item["declarations"])


def q7841_profile():
    return {
        "kind": "q7841", "collection": "q7841", "scope": "q7841_helper_validation_only",
        "identity_key": "q", "manifest": H.HOSTED_ROOT + "q7841_packet.json",
        "workflow": WORKFLOW, "extra_tools": [H.HOSTED_ROOT + "q7841_verify.py"],
        "validate": validate_packet, "inspect": inspect_q7841, "stage": staged_q7841,
    }


if __name__ == "__main__":
    sys.exit(H.main(q7841_profile()))
