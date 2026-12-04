#!/usr/bin/env python3
"""Check four supplemental W35 bounds; never certify an exponent exclusion."""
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
BOUNDS_ROOT = V.WORKER + "bounds/"
REQUIRED_MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1"
WORKFLOW = ".github/workflows/math-fleet-w35-bounds-check.yml"

# Independent fixed type expectations. These are never extracted from the
# candidate during checking. A bare @constant must inhabit the entire forall
# type directly, with no tactics or inserted mathematical implications.
EXPECTED_TYPES = {
    "OMA.W35.w35_weighted_abund": """∀ {m K K' : _root_.Nat} {P A : _root_.Finset _root_.Nat}
    (hP : ∀ p ∈ P, _root_.Nat.Prime p ∧ p ≠ 2) (hK' : 0 < K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p) (hA : A ⊆ P),
    K' * ∏ p ∈ A, (p + 1) < 2 * K * ∏ p ∈ A, p""",
    "OMA.W35.w35_master5_even": """∀ {m : _root_.Nat} {P : _root_.Finset _root_.Nat}
    (hP : ∀ p ∈ P, _root_.Nat.Prime p ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1)
    (β : _root_.Nat → _root_.Rat)
    (hB : ∀ p ∈ P, 1 + 1 / (p : _root_.Rat) ≤ β p ∧
      β p ≤ ((p : _root_.Rat) + 1) / ((p : _root_.Rat) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : _root_.Nat, _root_.Nat.Prime c' → c' ≠ 2 →
        c' ∉ ({5} : _root_.Finset _root_.Nat) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : _root_.Rat) + 1) / ((c : _root_.Rat) - 1) →
      (1 + 1 / (c : _root_.Rat)) * β p ≤ β c)
    (thr : _root_.Nat) (I IL Ms : _root_.Finset _root_.Nat)
    (hIP : I ⊆ P) (hI : ∀ p ∈ P, p < thr → p ∈ I)
    (hIL : ∀ q ∈ I, (∀ c : _root_.Nat, _root_.Nat.Prime c →
      c ≠ 2 → c ∣ q + 1 → c = 5) → q ∈ IL) (hILI : IL ⊆ I)
    (hMs : ∀ q ∈ ({3, 7, 31, 127} : _root_.Finset _root_.Nat),
      thr ≤ q → q ∉ I → q ∈ Ms)
    (hMs2 : ∀ q ∈ Ms, 2 ≤ q)
    (c5 : _root_.Nat) (hc5 : 5 ^ c5 ∣ ∏ p ∈ I, (p + 1))
    (zm : _root_.Nat) (hzm2 : 2 ≤ zm)
    (hzm : ∀ q : _root_.Nat, _root_.Nat.Prime q → thr ≤ q → q ∉ I →
      (∀ c : _root_.Nat, _root_.Nat.Prime c → c ≠ 2 → c ∣ q + 1 → c = 5) →
      5 ∣ q + 1 → zm ≤ q),
    2 ≤ (1 + 1 / (2 : _root_.Rat) ^ m) * (626 / 625) * ((∏ q ∈ IL, β q) *
      (∏ q ∈ Ms, (((q : _root_.Rat) + 1) / ((q : _root_.Rat) - 1))) * (2048 / 2047) *
      (((zm : _root_.Rat) + 1) / ((zm : _root_.Rat) - 1)) ^ (3 - c5))""",
    "OMA.W35.w35_fin32": """∀ {m : _root_.Nat} (hm : 32 ≤ m) {X : _root_.Rat}
    (h : 2 ≤ (1 + 1 / (2 : _root_.Rat) ^ m) * (626 / 625) * X)
    (hlt : (1 + 1 / 4294967296) * (626 / 625) * X < 2), _root_.False""",
    "OMA.W35.w35_q7841_five_and_lower": """∀ {m : _root_.Nat}
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1),
    5 ∣ 2 ^ m + 1 ∧ 32 ≤ m""",
}
DECLARATIONS = list(EXPECTED_TYPES)
EXPECTED_TYPES_SHA256 = V.sha256(json.dumps(
    EXPECTED_TYPES, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode())


def validate_packet(packet):
    V.require(packet.get("schema_version") == 1 and packet.get("scope") == "bounds_validation_only",
              "wrong bounds packet format")
    V.require(packet.get("official_checked") is False and packet.get("target_complete") is False,
              "supplemental bounds must not claim official checking or target completion")
    V.require(packet.get("target_id") == H.TARGET, "wrong bounds research context")
    V.require(packet.get("checker_commit") == V.CHECKER and packet.get("formal_commit") == V.FORMAL,
              "bounds packet has different pins")
    bounds = packet["bounds"]
    V.require(isinstance(bounds, list) and len(bounds) == 1, "expected exactly one supplemental bounds file")
    item = bounds[0]
    V.require(item["name"] == "chain7841_bounds", "unexpected supplemental bounds identity")
    V.require(item["source"] == BOUNDS_ROOT + "Chain7841Bounds.lean", "unexpected bounds source path")
    V.require(re.fullmatch(r"[0-9a-f]{64}", item["sha256"]) is not None, "invalid bounds source hash")
    V.require(item["required_module"] == REQUIRED_MODULE, "unexpected bounds ancestor")
    V.require(item["declarations"] == DECLARATIONS, "wrong bounds theorem identities")
    V.require(item["expected_types_sha256"] == EXPECTED_TYPES_SHA256,
              "bounds packet disagrees with independently fixed expected types")
    V.require(item["signature_policy"] == "direct_full_forall_type_ascription",
              "unexpected bounds signature policy")
    V.require("balance_theorem" not in item and "q" not in item,
              "supplemental bounds must not masquerade as an exponent exclusion")
    return bounds


def inspect_bounds(source, item):
    module, declarations = H.inspect_theorem_source(source)
    V.require(module == REQUIRED_MODULE and declarations == DECLARATIONS,
              "bounds file must declare exactly the four expected theorems")
    return module, declarations


def signature_guards():
    return "\n".join("example : " + expected + " :=\n  @_root_." + theorem + "\n"
                     for theorem, expected in EXPECTED_TYPES.items())


def staged_bounds(source, item):
    text = source.rstrip() + "\n\n" + signature_guards()
    return H.append_axiom_audit(text, item["declarations"])


def bounds_profile():
    return {
        "kind": "bounds", "collection": "bounds", "scope": "bounds_validation_only",
        "identity_key": "name", "manifest": H.HOSTED_ROOT + "bounds_packet.json",
        "workflow": WORKFLOW, "extra_tools": [H.HOSTED_ROOT + "bounds_verify.py"],
        "validate": validate_packet, "inspect": inspect_bounds, "stage": staged_bounds,
    }


if __name__ == "__main__":
    sys.exit(H.main(bounds_profile()))
