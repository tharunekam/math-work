#!/usr/bin/env python3
"""Focused byte/inventory/provenance checks; never invokes Lean."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
SOURCE_SHA = "f5e1470a6a6d976711a4e4c6bdbc4b8e2339e014962d3b3e428cf01c216f4055"
PRIOR_SHA = "8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8"
FAILURE_SHA = "47f4d4cd560abe5093336643efcc11e2ca117d435776e2f3f70a649cdc24d58c"
PREFIX_SHA = "4449a68568b0113068d2d3ea78e735b597d8251045335ca3c99443644d9d2a76"
groups = []


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(name, condition):
    if not condition:
        raise SystemExit("FAIL: " + name)
    groups.append({"name": name, "passed": True})


source_path = ROOT / "PatternNormalization35Review.lean"
old_path = ROOT / "reference/PatternNormalization35Review.v5.lean"
source, old = source_path.read_text(), old_path.read_text()
require("exact_current_and_prior_source_pins", sha(source_path) == SOURCE_SHA and sha(old_path) == PRIOR_SHA)
header = ("theorem transposeRaw_parity (i : PatternIndex) :\n"
          "    transposeRaw i =\n"
          "      if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by\n")


def split_body(text):
    start = text.index(header) + len(header)
    end = text.index("\n#check transposeRaw_parity", start)
    return text[:start], text[start:end], text[end:]


before, body, after = split_body(source)
old_before, old_body, old_after = split_body(old)
require("only_fifth_proof_body_changed", before == old_before and after == old_after)
require("exact_local_generic_body", body == (ROOT / "PROOF_BODY.txt").read_text()
        and len(old_body.encode()) == 514 and len(body.encode()) == 623)
require("generic_length_and_array_precede_specialization",
        "have lookup_eq (n : ℕ) (values : Array ℕ) (f : Fin n → ℕ)" in body
        and body.index("_ = f j := Array.getElem_ofFn hi") < body.index("lookup_eq 658 transposeRows"))


def names(text):
    return re.findall(r"^theorem\s+(\w+)", text, re.M)


def reports(text):
    return re.findall(r"^#print axioms (\S+)", text, re.M)


inventory = json.loads((ROOT / "theorem-inventory.json").read_text())
require("all_26_ordered_declarations_and_reports_retained", len(names(source)) == 26
        and names(source) == names(old) == reports(source) == reports(old)
        and inventory["theorems"] == ["Packing35.PatternNormalizationReview." + n for n in names(source)])
require("unchanged_imports_options_and_progress_markers",
        re.findall(r"^(?:import|set_option|#check) .*$", source, re.M)
        == re.findall(r"^(?:import|set_option|#check) .*$", old, re.M))
require("no_new_public_or_unchecked_proof_mechanism", not re.search(
    r"\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s", source, re.M)
    and len(re.findall(r"^theorem\s", source, re.M)) == 26)

failure_path = ROOT / "reference/failed-full-v7-receipt.json"
prefix_path = ROOT / "reference/parity-comparison-receipt.json"
require("genuine_receipt_pins", sha(failure_path) == FAILURE_SHA and sha(prefix_path) == PREFIX_SHA)
failure = json.loads(failure_path.read_text())
module = next(x for x in failure["compile_ledger"]["modules"] if x["module"] == "PatternNormalization35Review")
error = module["compiler_errors"][0]
require("actual_first_error_and_failure_scope", module["source_sha256"] == PRIOR_SHA
        and module["exit_code"] == -15 and module["stopped_for"] == "module_timeout"
        and error["pos"]["line"] == 823 and error["endPos"]["line"] == 836
        and "timeout at `whnf`" in error["data"] and "20000000" in error["data"]
        and not failure["kernel_compile_success"] and not failure["helper_check_passed"])
prefix = json.loads(prefix_path.read_text())
j = next(x for x in prefix["compile_ledger"]["modules"] if x["module"] == "PatternPrefixJReview")
require("prior_success_limited_to_four_statement_prefix", j["exit_code"] == 0
        and j["kernel_compile_success"] and not prefix["helper_check_passed"]
        and len([n for n in prefix["axioms"] if n.startswith("Packing35.PatternPrefixJReview.")]) == 4)

review = json.loads((ROOT / "SOURCE_REVIEW.json").read_text())
require("independent_source_review_present", SOURCE_SHA in json.dumps(review)
        and FAILURE_SHA in json.dumps(review))
provenance = json.loads((ROOT / "source-provenance.json").read_text())
require("uncompiled_scope_and_unchanged_gate", provenance["source"]["sha256"] == SOURCE_SHA
        and all(provenance["scope"][k] is False for k in ["lean_executed", "kernel_compile_success",
        "helper_check_passed", "official_checked", "full_root_accepted", "publication_ready",
        "source_options_changed", "runtime_caps_changed", "network_access", "frozen_packets_modified"])
        and provenance["next_gate"]["prefix_reports"] == 8
        and provenance["next_gate"]["total_reports"] == 68
        and provenance["next_gate"]["prefix_timeout_seconds"] == 180)

result = {"kind": "focused_static_source_preservation_review", "passed": True,
          "source_sha256": SOURCE_SHA, "groups": groups, "group_count": len(groups),
          "lean_executed": False, "kernel_checked": False, "resource_bound_established": False,
          "official_checked": False, "full_root_accepted": False}
(ROOT / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"passed": True, "groups": len(groups), "source_sha256": SOURCE_SHA,
                  "kernel_checked": False}))
