#!/usr/bin/env python3
"""Reconstruct exact diagnostic prefixes and verify scope; never run Lean."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
FULL_SHA = "43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162"
EXPECTED = {
    "C": ("c2d66823ad9d5b92cc4e8fb7ff8e63e571ab1bafb1915dec520a5f4e8bf2da4c", 20073, 768,
          ["catalogRows_size", "transposeRows_size", "catalogIndex_bounded", "transposeRaw_bounded"]),
    "D": ("6f1066e90e9e61157ea17e766737e581cf937ec4ec8fa77751ce25be032fd2d4", 20333, 776,
          ["catalogRows_size", "transposeRows_size", "catalogIndex_bounded", "transposeRaw_bounded", "transposeIndex_involutive"]),
    "E": ("106cc855c4c70219f92dd574374db45c7d8ad2c637d68fff378e8eade0efff72", 25001, 873,
          ["catalogRows_size", "transposeRows_size", "catalogIndex_bounded", "transposeRaw_bounded", "transposeIndex_involutive",
           "transposeIndex_no_fixed", "representatives_card", "representatives_lower", "normalizeIndex_mem"]),
}


def digest(body):
    return hashlib.sha256(body).hexdigest()


def record(path):
    b = path.read_bytes()
    return {"path": path.relative_to(HERE).as_posix(), "bytes": len(b), "sha256": digest(b)}


def need(ok, name):
    if not ok:
        raise ValueError(name)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    original = (HERE / "reference/PatternNormalization35Review.v3.lean").read_bytes()
    need(digest(original) == FULL_SHA and len(original) == 34580, "exact frozen full V3 source")
    construction = json.loads((HERE / "prefix-construction.json").read_text())
    need(construction["full_source_sha256"] == FULL_SHA, "construction source binding")
    preamble = construction["common_preamble_utf8"].encode()
    need(preamble.startswith(b"/-\n") and not preamble.startswith(b"/-!"), "ordinary leading comment")
    need(digest(preamble) == construction["common_preamble_sha256"], "exact common preamble")
    parser = HERE / "reference/verify-static-v1.py"
    need(digest(parser.read_bytes()) == "e70b862ae4bbe12656cc0dc89c7204ec5ee060770cac4dbe477a52120f08f45c",
         "pinned lexical parser")
    strip = runpy.run_path(str(parser))["lean_code"]
    summaries = []
    for item in construction["prefixes"]:
        tag = item["tag"]
        expected_sha, cut, line, claims = EXPECTED[tag]
        namespace = "Packing35.PatternPrefix" + tag + "Review"
        need(item["cut_end_byte_exclusive"] == cut and item["cut_through_line"] == line, "exact cut")
        prefix = original[:cut]
        need(prefix.count(b"\n") == line and digest(prefix) == item["original_prefix_sha256"], "prefix provenance")
        need(prefix.endswith(("#check " + claims[-1] + "\n").encode()), "complete last command")
        old_ns = b"namespace Packing35.PatternNormalizationReview\n"
        new_ns = ("namespace " + namespace + "\n").encode()
        need(prefix.count(old_ns) == 1, "one namespace opening to rename")
        need(item["namespace_rename"] == {"from": old_ns.decode(), "to": new_ns.decode(), "occurrences": 1}, "exact rename record")
        suffix = ("\n" + "".join("#print axioms " + n + "\n" for n in claims)
                  + "\nend " + namespace + "\n").encode()
        need(item["appended_suffix_utf8"].encode() == suffix and digest(suffix) == item["appended_suffix_sha256"], "exact suffix")
        rebuilt = preamble + prefix.replace(old_ns, new_ns) + suffix
        p = HERE / item["source"]
        need(p.read_bytes() == rebuilt and digest(rebuilt) == expected_sha == item["source_sha256"]
             and len(rebuilt) == item["source_bytes"], "byte-exact diagnostic reconstruction")
        code = strip(rebuilt.decode())
        need(re.findall(r"^import\s+(\S+)", code, re.M) == ["PhysicalSymmetry35Review"], "exact import")
        need(re.findall(r"^namespace\s+(\S+)", code, re.M) == [namespace]
             and re.findall(r"^end\s+(\S+)", code, re.M) == [namespace], "closed distinct namespace")
        need(re.findall(r"^theorem\s+(\w+)", code, re.M) == claims, "exact prefix claims")
        need(re.findall(r"^#print axioms\s+(\w+)", code, re.M) == claims, "exact prefix reports")
        need(re.findall(r"^#check\s+(\w+)", code, re.M) == claims, "retained progress markers")
        forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "unsafe", "extern",
                     "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC"}
        need(not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code)) & forbidden, "no bypass tokens")
        need(not re.search(r"#\s*eval\b|\+native\b", code), "no evaluation/native option")
        summaries.append({"source": record(p), "namespace": namespace,
                          "claims": [namespace + "." + n for n in claims], "reports": len(claims)})
    need([x["reports"] for x in summaries] == [4, 5, 9], "three diagnostic modules with4/5/9 reports")
    introduced_intervals = []
    previous_cut = 19948
    for tag, claims in [("C", ["transposeRaw_bounded"]), ("D", ["transposeIndex_involutive"]),
                        ("E", ["transposeIndex_no_fixed", "representatives_card", "representatives_lower", "normalizeIndex_mem"])]:
        cut = EXPECTED[tag][1]
        introduced = original[previous_cut:cut]
        need(re.findall(r"^theorem\s+(\w+)", strip(introduced.decode()), re.M) == claims,
             "exact introduced claims for " + tag)
        introduced_intervals.append({"tag": tag, "bytes_added": len(introduced), "claims_added": claims})
        previous_cut = cut
    success_path = HERE / "reference/successful-prefix-v1-receipt.json"
    need(digest(success_path.read_bytes()) == "c39f87a19ca1893f76789a2fc5d1d8597dacb1377cd4b8ae4204a0e6590738c7", "exact successful A/B receipt")
    success = json.loads(success_path.read_text())
    need(success["kernel_compile_success"] is True and success["helper_check_passed"] is True
         and success["observed_axiom_report_count"] == 65, "actual65-report success")
    success_modules = {m["module"]: m for m in success["compile_ledger"]["modules"]}
    observed_prefixes = []
    for name, expected_sha, elapsed in [
        ("PatternPrefixAReview", "8e19212bfd2266f96fc72b95f19f0864d568ee2766cacb7982bd8db94d9dd330", 4.604992433000007),
        ("PatternPrefixBReview", "ab635b4ba72d5be3625fed231ba8b90e21dfc867a780775b5227b777ef44ad1b", 20.218948413999982)]:
        m = success_modules[name]
        need(m["source_sha256"] == expected_sha and m["exit_code"] == 0
             and m["kernel_compile_success"] is True and m["elapsed_seconds"] == elapsed, "actual prefix success " + name)
        for key in ["cgroup_memory_events_before", "cgroup_memory_events_after"]:
            need(all(int(line.split()[1]) == 0 for line in m[key].splitlines()), "zero recorded memory counters " + name)
        observed_prefixes.append({"module": name, "elapsed_seconds": elapsed, "all_recorded_memory_counters_zero": True})
    receipt_path = HERE / "reference/failed-full-v5-receipt.json"
    need(digest(receipt_path.read_bytes()) == "dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984",
         "exact genuine failed receipt")
    receipt = json.loads(receipt_path.read_text())
    failed = next(x for x in receipt["compile_ledger"]["modules"] if x["module"] == "PatternNormalization35Review")
    need(failed["source_sha256"] == FULL_SHA and failed["exit_code"] == -9 and failed["stopped_for"] is None
         and failed["elapsed_seconds"] == 53.25077604499995 and failed["compiler_errors"] == [], "actual failure scope")
    prov = json.loads((HERE / "source-provenance.json").read_text())
    for row in prov["references"]:
        need(record(HERE / row["path"]) == row, "reference " + row["path"])
    for row in prov["protected_files"]:
        p = HERE.parent / row["path"]
        need(p.stat().st_size == row["bytes"] and digest(p.read_bytes()) == row["sha256"], "frozen file " + row["path"])
    for p in HERE.rglob("*.json"):
        json.loads(p.read_text())
    for p in HERE.rglob("*.py"):
        ast.parse(p.read_text(), filename=str(p))
    result = {"status": "EXACT_PREFIX_STATIC_CHECKS_PASS_NOT_KERNEL_CHECKED", "prefixes": summaries,
        "full_source_sha256": FULL_SHA, "construction": record(HERE / "prefix-construction.json"),
        "introduced_intervals": introduced_intervals, "observed_prior_prefixes": observed_prefixes,
        "diagnostic_prefix_claims": 18, "intended_hosted_module_count": 5,
        "intended_hosted_report_count": 78, "source_namespace_collision": False,
        "full_source_modified": False, "lean_executed": False, "kernel_checked": False,
        "full_pattern_24_theorem_acceptance_claimed": False, "official_checked": False,
        "full_root_accepted": False, "network_accessed": False, "job_launched": False,
        "runtime_caps_increased": False,
        "limitation": "Only actual bounded prefix compilation can localize the failure; no full Pattern acceptance follows from either prefix."}
    if args.write:
        (HERE / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        actual = [record(p) for p in sorted(HERE.rglob("*")) if p.is_file() and p.name != "MANIFEST.json"]
        need(actual == manifest["files"], "exact frozen manifest")
    print(json.dumps({k: result[k] for k in ("status", "prefixes", "diagnostic_prefix_claims", "kernel_checked")}, indent=2))


if __name__ == "__main__":
    main()
