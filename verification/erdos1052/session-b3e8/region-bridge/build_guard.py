#!/usr/bin/env python3
"""Derive independent regional contracts from the immutable canonical H3 body.

This is source construction only. It supplies no concrete search closures.
The generated module must still pass strict Lean compilation and kernel replay.
"""

import argparse
import hashlib
import json
import re
from pathlib import Path


NAMESPACE = "E1052SessionB3e8.RegionBridgeTypeGuard"
BRIDGE = "E1052SessionB3e8.RegionBridge"
CANONICAL = "OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3"
BRIDGE_DECLARATIONS = [
    "RejectedSearchesIn", "rejected_search_at_of_local_rows",
    "rejected_searches_in_of_local_rows", "registered_in_of_rejected_searches",
    "registered_in_of_local_rows",
]
GUARD_DECLARATIONS = [
    "original_H3_definition", "regional_search_definition",
    "pointwise_cover_contract", "regional_search_contract",
    "registered_from_rejected_contract", "registered_from_rows_contract",
]


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def generate(canonical_bytes, bridge_bytes):
    canonical = canonical_bytes.decode("utf-8", errors="strict")
    bridge = bridge_bytes.decode("utf-8", errors="strict")
    marker = "def H3 : Prop := "
    stop = "\n\n/-- Bound the binary exponent for the surviving even exponents and large Fermat primes. -/"
    need(canonical.count(marker) == 1 and canonical.count(stop) == 1,
         "unambiguous original canonical H3 declaration")
    original = canonical.split(marker, 1)[1].split(stop, 1)[0]
    head = "∀ n w z s : ℕ, "
    need(original.startswith(head) and original.count(head) == 1,
         "exact original n/w/z/s binder")
    regional = head + "region w → " + original[len(head):]
    need(bridge.count(regional) == 2, "both full regional H3 bodies preserve the canonical body")
    need(bridge.splitlines()[0] == "import H3ConditionalSuffixB3e8", "exact verified prefix import")
    declarations = re.findall(r"(?m)^(?:def|theorem) ([A-Za-z0-9_]+)", bridge)
    need(declarations == BRIDGE_DECLARATIONS, "exact five bridge declarations")
    need(bridge.count("namespace " + BRIDGE + "\n") == 1 and
         bridge.count("end " + BRIDGE + "\n") == 1, "owned bridge namespace")
    oracle = """∀ w : Nat, region w → 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
      _root_.WitegMaskTables.kept w = false →
      ∃ e : Nat, e ≤ 53 ∧
        ((_root_.WitegForest.searchMode w e .ordinary).unresolved = 0 ∨
         (_root_.WitegForest.searchMode w e .sixHoles).unresolved = 0)"""
    ordinary = """∀ w : Nat, region w → w ∈ _root_.WitegRejectedCover.ordinaryRows →
      (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0"""
    holes = """∀ w : Nat, region w → w ∈ _root_.WitegRejectedCover.sixHoleRows →
      (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0"""
    source = """import RegionBridgeB3e8

/-!
# Independent canonical type contracts for the regional Erdős 1052 bridge

Session sess-20261214-0606-b3e8. This verification module expands every regional
premise and transcribes the original canonical H3 body from its pinned source.
It supplies no concrete row closures or complete H3 proof.
-/

set_option autoImplicit false

namespace """ + NAMESPACE + "\n\n"
    source += ("theorem original_H3_definition :\n    _root_." + CANONICAL + " =\n"
               "    (" + original + ") := rfl\n\n")
    source += ("theorem regional_search_definition (region : Nat → Prop) :\n"
               "    _root_." + BRIDGE + ".RejectedSearchesIn region =\n"
               "    (" + oracle + ") := rfl\n\n")
    source += """theorem pointwise_cover_contract :
    ∀ w : Nat, 2626 ≤ w → w % 4 = 1 →
      _root_.WitegMaskTables.kept w = false →
      (w ∈ _root_.WitegRejectedCover.ordinaryRows →
        (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) →
      (w ∈ _root_.WitegRejectedCover.sixHoleRows →
        (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0) →
      ∃ e : Nat, e ≤ 53 ∧
        ((_root_.WitegForest.searchMode w e .ordinary).unresolved = 0 ∨
         (_root_.WitegForest.searchMode w e .sixHoles).unresolved = 0) :=
  @_root_.""" + BRIDGE + ".rejected_search_at_of_local_rows\n\n"
    source += ("theorem regional_search_contract :\n    ∀ region : Nat → Prop,\n"
               "    (" + ordinary + ") →\n    (" + holes + ") →\n    (" + oracle + ") :=\n"
               "  @_root_." + BRIDGE + ".rejected_searches_in_of_local_rows\n\n")
    source += ("theorem registered_from_rejected_contract :\n    ∀ region : Nat → Prop,\n"
               "    (" + oracle + ") →\n    " + regional + " :=\n"
               "  @_root_." + BRIDGE + ".registered_in_of_rejected_searches\n\n")
    source += ("theorem registered_from_rows_contract :\n    ∀ region : Nat → Prop,\n"
               "    (" + ordinary + ") →\n    (" + holes + ") →\n    " + regional + " :=\n"
               "  @_root_." + BRIDGE + ".registered_in_of_local_rows\n\n")
    source += "end " + NAMESPACE + "\n\n"
    names = [BRIDGE + "." + n for n in BRIDGE_DECLARATIONS]
    names += [NAMESPACE + "." + n for n in GUARD_DECLARATIONS]
    source += "".join("#print axioms " + name + "\n" for name in names)
    data = source.encode("utf-8")
    report = {
        "schema": "e1052-regional-canonical-contract-source-v1",
        "session_id": "sess-20261214-0606-b3e8",
        "canonical_source": binding(canonical_bytes), "bridge_source": binding(bridge_bytes),
        "original_H3_body": binding(original.encode("utf-8")),
        "regional_H3_body": binding(regional.encode("utf-8")), "guard_source": binding(data),
        "canonical_type": CANONICAL, "bridge_declarations": BRIDGE_DECLARATIONS,
        "guard_declarations": GUARD_DECLARATIONS, "required_axiom_reports": names,
        "canonical_body_transformation": "Insert only region w → after the exact ∀ n w z s : ℕ, binder.",
        "both_bridge_inline_bodies_match": True, "expanded_rejection_premise": True,
        "source_construction_only": True, "new_Lean_execution": False,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None,
    }
    return data, report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--canonical", type=Path, required=True)
    parser.add_argument("--bridge", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    args = parser.parse_args()
    data, report = generate(args.canonical.read_bytes(), args.bridge.read_bytes())
    args.output.write_bytes(data)
    args.manifest.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    need(__debug__, "optimized Python is not permitted")
    main()
