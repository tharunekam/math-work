#!/usr/bin/env python3
"""Exact prefix construction and scope checks; no Lean invocation."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
SOURCE_SHA = "90ecb931f9cd6480a7ef9ac4ff39755adb7b91ba2ad5171659929d87aa7bbe70"
FULL_SHA = "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
MANIFEST_SHA = "d4847267b30d2fef4ab8bb242412ed5f96fbe01853d763109d583ba908a85836"
CONSTRUCTION_SHA = "853e418e622aa809691daef1b874528c245db6511ba6d3f98b6bea35aa9b45b3"
groups = []


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(name, condition):
    if not condition:
        raise SystemExit("FAIL: " + name)
    groups.append({"name": name, "passed": True})


construction_bytes = (ROOT / "prefix-construction.json").read_bytes()
require("exact_construction_pin", digest(construction_bytes) == CONSTRUCTION_SHA)
construction = json.loads(construction_bytes)
full = (ROOT / construction["full_source"]["path"]).read_bytes()
manifest_bytes = (ROOT / construction["full_source_manifest"]["path"]).read_bytes()
require("frozen_full_candidate_and_manifest_pins", digest(full) == FULL_SHA
        and digest(manifest_bytes) == MANIFEST_SHA)
record = construction["prefixes"][0]
require("single_requested_L8_identity", len(construction["prefixes"]) == 1
        and record["module"] == "PatternPrefixLReview"
        and record["namespace"] == "Packing35.PatternPrefixLReview"
        and record["axiom_report_count"] == 8)
prefix = full[:record["cut_end_byte_exclusive"]].decode()
require("exact_complete_eighth_marker_cut", record["cut_end_byte_exclusive"] == 24661
        and prefix.endswith("#check transposeIndex_no_fixed\n")
        and prefix.count("\n") == record["cut_through_line"] == 875
        and digest(prefix.encode()) == record["original_prefix_sha256"])
rename = record["namespace_rename"]
require("one_distinct_namespace_substitution", prefix.count(rename["from"]) == 1
        and rename["from"] == "namespace Packing35.PatternNormalizationReview\n"
        and rename["to"] == "namespace Packing35.PatternPrefixLReview\n")
preamble = construction["common_preamble_utf8"]
suffix = record["appended_suffix_utf8"]
reconstructed = preamble + prefix.replace(rename["from"], rename["to"]) + suffix
source_path = ROOT / record["source"]
source = source_path.read_text()
require("byte_exact_prefix_reconstruction", source == reconstructed
        and len(source.encode()) == record["source_bytes"] == 25357
        and digest(source.encode()) == record["source_sha256"] == SOURCE_SHA)
require("ordinary_preamble_and_import_header", preamble.startswith("/-\n")
        and not preamble.startswith("/-!") and preamble.endswith("-/\n\n")
        and source[len(preamble):].startswith("import PhysicalSymmetry35Review\n")
        and re.findall(r"^import (\S+)", source, re.M) == ["PhysicalSymmetry35Review"])
names = re.findall(r"^theorem\s+(\w+)", source, re.M)
reports = re.findall(r"^#print axioms (\S+)", source, re.M)
markers = re.findall(r"^#check (\S+)", source, re.M)
require("all_eight_theorem_report_marker_pairs", len(names) == 8 and names == reports == markers
        and record["theorems"] == [record["namespace"] + "." + n for n in names]
        and names == re.findall(r"^theorem\s+(\w+)", full.decode(), re.M)[:8])
require("matching_namespace_close_and_retained_options",
        source.count("namespace Packing35.PatternPrefixLReview\n") == 1
        and source.endswith("end Packing35.PatternPrefixLReview\n")
        and re.findall(r"^set_option .*$", source, re.M)
        == re.findall(r"^set_option .*$", full.decode(), re.M)
        and not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s", source, re.M))
require("genuine_context_receipt_pins",
        digest((ROOT / "reference/failed-k-receipt.json").read_bytes())
        == "f61d356725eac4fe5c8e13bb2c07d259911f44b23e31702e719c582220705643"
        and digest((ROOT / "reference/failed-k-artifact-integrity.json").read_bytes())
        == "cd4de52f03d4db099fdd726393c327b761b0866d5828f3b8e29e65d6bacff696")
prior_k = (ROOT / "reference/PatternPrefixKReview.lean").read_text()
require("only_explicit_arguments_and_diagnostic_names_differ_from_K",
        digest(prior_k.encode()) == "06cb748fe4433cb9c0871dec3aec48736208343441117858a78ed6acdc6f11d7"
        and prior_k.count("getElem!_pos _ _ hi") == 1
        and prior_k.count("Pattern V6") == 1
        and source == prior_k.replace("Packing35.PatternPrefixKReview", "Packing35.PatternPrefixLReview")
            .replace("Pattern V6", "Pattern V7")
            .replace("getElem!_pos _ _ hi", "getElem!_pos (Array.ofFn f) j.val hi"))
review = json.loads((ROOT / "SOURCE_REVIEW.json").read_text())
require("independent_construction_review_present", SOURCE_SHA in json.dumps(review)
        and FULL_SHA in json.dumps(review) and CONSTRUCTION_SHA in json.dumps(review))
scope = construction["scope"]
require("strict_diagnostic_scope", scope["diagnostic_only"] and scope["prefix_reports"] == 8
        and scope["dependency_reports"] == 60 and scope["total_modules"] == 3
        and scope["total_reports"] == 68 and scope["prefix_timeout_seconds"] == 180
        and all(scope[k] is False for k in ["source_or_runtime_policy_changed", "lean_executed",
                                           "kernel_checked", "full_root_accepted", "official_checked"]))
result = {"kind": "focused_exact_prefix_static_review", "passed": True,
          "source_sha256": SOURCE_SHA, "groups": groups, "group_count": len(groups),
          "lean_executed": False, "kernel_checked": False, "prefix_accepted": False,
          "full_candidate_accepted": False, "full_root_accepted": False, "official_checked": False}
(ROOT / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"passed": True, "groups": len(groups), "source_sha256": SOURCE_SHA,
                  "kernel_checked": False}))
