#!/usr/bin/env python3
"""Exact prefix construction and scope checks; no Lean invocation."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
SOURCE_SHA = "06cb748fe4433cb9c0871dec3aec48736208343441117858a78ed6acdc6f11d7"
FULL_SHA = "f5e1470a6a6d976711a4e4c6bdbc4b8e2339e014962d3b3e428cf01c216f4055"
MANIFEST_SHA = "aa25c82353e290a6ebbddf327f35d39c6ebedcb9fef9b4d6d34c560b5279eee2"
CONSTRUCTION_SHA = "f6556897ae5f7a6c3dcd79560244d29398fc0897b4f8e98e9b78ecc2aca16095"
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
require("single_requested_K8_identity", len(construction["prefixes"]) == 1
        and record["module"] == "PatternPrefixKReview"
        and record["namespace"] == "Packing35.PatternPrefixKReview"
        and record["axiom_report_count"] == 8)
prefix = full[:record["cut_end_byte_exclusive"]].decode()
require("exact_complete_eighth_marker_cut", record["cut_end_byte_exclusive"] == 24644
        and prefix.endswith("#check transposeIndex_no_fixed\n")
        and prefix.count("\n") == record["cut_through_line"] == 875
        and digest(prefix.encode()) == record["original_prefix_sha256"])
rename = record["namespace_rename"]
require("one_distinct_namespace_substitution", prefix.count(rename["from"]) == 1
        and rename["from"] == "namespace Packing35.PatternNormalizationReview\n"
        and rename["to"] == "namespace Packing35.PatternPrefixKReview\n")
preamble = construction["common_preamble_utf8"]
suffix = record["appended_suffix_utf8"]
reconstructed = preamble + prefix.replace(rename["from"], rename["to"]) + suffix
source_path = ROOT / record["source"]
source = source_path.read_text()
require("byte_exact_prefix_reconstruction", source == reconstructed
        and len(source.encode()) == record["source_bytes"] == 25340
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
        source.count("namespace Packing35.PatternPrefixKReview\n") == 1
        and source.endswith("end Packing35.PatternPrefixKReview\n")
        and re.findall(r"^set_option .*$", source, re.M)
        == re.findall(r"^set_option .*$", full.decode(), re.M)
        and not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s", source, re.M))
require("genuine_context_receipt_pins",
        digest((ROOT / "reference/failed-full-v7-receipt.json").read_bytes())
        == "47f4d4cd560abe5093336643efcc11e2ca117d435776e2f3f70a649cdc24d58c"
        and digest((ROOT / "reference/parity-comparison-receipt.json").read_bytes())
        == "4449a68568b0113068d2d3ea78e735b597d8251045335ca3c99443644d9d2a76")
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
