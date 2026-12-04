#!/usr/bin/env python3
"""Freeze a diagnostic-only Pattern prefix request on the verified w10 checkpoint."""
import argparse
import json
import re
from datetime import datetime, timezone
from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--parent", required=True)
    p.add_argument("--version", type=int, choices=[1, 2, 3, 4], default=1)
    p.add_argument("--packet-manifest-sha256")
    p.add_argument("--source-manifest-sha256")
    a = p.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}", a.parent)
    packet = "hosted-lean-pattern-parity-v1" if a.version == 4 else f"hosted-lean-pattern-prefix-v{a.version}"
    source = f"c3333-pattern-prefix-diagnostic-v{a.version}"
    if a.version == 1:
        packet_hash = "d8052875aeed044e5513a34414aae595634a041518d9797e5d080ae10d77ab28"
        source_hash = "5f4a6514c6e11bb89141c2d3b8534acbb7a2fd5af2a43b5de2e3371962d5f24c"
        names = ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixAReview", "PatternPrefixBReview"]
        counts = [23, 37, 2, 3]
        closing_review = "PATTERN-PREFIX-CLOSING-REVIEW.json"
    else:
        packet_hash, source_hash = a.packet_manifest_sha256, a.source_manifest_sha256
        assert packet_hash and re.fullmatch(r"[0-9a-f]{64}", packet_hash)
        assert source_hash and re.fullmatch(r"[0-9a-f]{64}", source_hash)
        if a.version == 2:
            names = ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixCReview", "PatternPrefixDReview", "PatternPrefixEReview"]
            counts = [23, 37, 4, 5, 9]
        elif a.version == 3:
            names = ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixFReview", "PatternPrefixGReview", "PatternPrefixHReview"]
            counts = [23, 37, 8, 13, 17]
        else:
            names = ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixIReview", "PatternPrefixJReview"]
            counts = [23, 37, 4, 4]
        closing_review = "PATTERN-PARITY-V1-CLOSING-REVIEW.json" if a.version == 4 else f"PATTERN-PREFIX-V{a.version}-CLOSING-REVIEW.json"
    files, source_files = frozen(packet, packet_hash), frozen(source, source_hash)
    request = json.loads(files["helper-request.json"])
    modules = request["modules"]
    assert [m["name"] for m in modules] == names
    assert [len(m["declarations"]) for m in modules] == counts
    assert len({n for m in modules for n in m["declarations"]}) == sum(counts)
    assert request["diagnostic_only"] is True and request["full_pattern_module_checked"] is False
    prior_run = 47274716696 if a.version >= 3 else 47266297729
    prior_bytes = (ROOT / f"bridge-observations/{prior_run}/recovered/research-helper-receipt.json").read_bytes()
    prior_hash = ("bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871" if a.version >= 3
                  else "dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984")
    assert meta(prior_bytes)["sha256"] == prior_hash
    prior = json.loads(prior_bytes)
    ledger = {r["module"]: r for r in prior["compile_ledger"]["modules"]}
    assert prior["helper_check_passed"] is False
    if a.version >= 3:
        assert prior["evidence_commit"] == "d560b54641fa42cf24e2a841edbb47b043f151b4"
        assert prior["module_count"] == 12 and prior["theorem_count"] == 191
        prior_integrity = json.loads((ROOT / f"bridge-observations/{prior_run}/artifact-integrity.json").read_bytes())
        assert prior_integrity["integrity_passed"] is True
        assert prior_integrity["raw_receipt_sha256"] == prior_hash
    for name in names[:2]:
        assert ledger[name]["kernel_compile_success"] is True
        assert meta(files["derived/" + name + ".lean"])["sha256"] == ledger[name]["source_sha256"]
    for m in modules[2:]:
        name = m["name"] + ".lean"
        assert source_files[name] == files["derived/" + name]
        assert meta(source_files[name])["sha256"] == m["sha256"]
    out, transport = ROOT / f"pattern-prefix-launch-v{a.version}", ROOT / f"pattern-prefix-transport-v{a.version}"
    assert not out.exists() and not transport.exists()
    payload = {}

    def add(path, data):
        assert path not in payload
        text = data.decode("utf-8")
        assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}", text)
        payload[path] = data

    for name, data in files.items():
        add(PREFIX + "/" + packet + "/" + name, data)
    workflow = ".github/workflows/c3333-pattern-prefix.yml"
    add(workflow, files["replay.yml"])
    update = PREFIX + f"/updates/pattern-prefix-v{a.version}"
    for name, data in source_files.items():
        add(update + "/" + source + "/" + name, data)
    for name in ["prepare_pattern_prefix_launch.py", "prepare_bridge_update.py",
                 "w10-merge-readback.json", "w10-checkpoint-readback.json",
                 closing_review]:
        add(update + "/" + name, (ROOT / name).read_bytes())
    if a.version == 2:
        successful_raw = (ROOT / "bridge-observations/47269846582/recovered/research-helper-receipt.json").read_bytes()
        assert meta(successful_raw)["sha256"] == "c39f87a19ca1893f76789a2fc5d1d8597dacb1377cd4b8ae4204a0e6590738c7"
        successful = json.loads(successful_raw)
        assert successful["helper_check_passed"] is True
        assert successful["evidence_commit"] == "58877c124ac7f988ddb6cdc8f1cef08e582b87f7"
        assert successful["module_count"] == 4 and successful["theorem_count"] == 65
        for name in ["prefix-result-v1-readback.json", "transport-old-archive-git-readback.json", "transport-old-archive-cleanup.json",
                     "canonical-publication-observation-20261204T0507Z.json"]:
            add(update + "/" + name, (ROOT / name).read_bytes())
    if a.version >= 3:
        for name in ["prepare_completed_results.py", "dual-results-v6-weighted-v1-readback.json",
                     "pr92-merge-readback.json", "pr92-checkpoint-readback.json", "BRIDGE-V6-RESULT-ANALYSIS.json"]:
            add(update + "/" + name, (ROOT / name).read_bytes())
    if a.version == 4:
        timeout_raw = (ROOT / "bridge-observations/47279022803/recovered/research-helper-receipt.json").read_bytes()
        assert meta(timeout_raw)["sha256"] == "58e1ef6e840229680a3170dff9d51d8061a9ed06d789fbdc278c01ad685bd179"
        timeout = json.loads(timeout_raw)
        assert timeout["helper_check_passed"] is False
        assert timeout["evidence_commit"] == "8132bd7ed766ce841a54641734cee3fedd6c4d4d"
        assert timeout["module_count"] == 5 and timeout["theorem_count"] == 98
        assert all(row["stopped_for"] == "module_timeout" and row["timeout_seconds"] == 180
                   for row in timeout["compile_ledger"]["modules"][2:])
        candidate_folder = "c3333-pattern-normalization-review-v5"
        candidate_hash = "52461165f3940f59ea19bdebb5f16881d51d1903f0bc42279b883c10b096ce9b"
        candidate = frozen(candidate_folder, candidate_hash)
        assert meta(candidate["PatternNormalization35Review.lean"])["sha256"] == "8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8"
        for name, data in candidate.items():
            add(update + "/full-candidate/" + candidate_folder + "/" + name, data)
        fold_folder = "c3333-cross-fold-preparation-v1"
        fold = frozen(fold_folder, "a3b5777432910b9f3d72ff7488e1ccbfd3e074b637091dbbc58ce18ce2721439")
        assert meta(fold["CrossFold35Review.lean"])["sha256"] == "b39f734c8a527510a1dca690774eeda7292a20b357edabe24f6c5568f5cc8735"
        for name, data in fold.items():
            add(update + "/uncompiled-side-preparation/" + fold_folder + "/" + name, data)
        for name in ["pr108-merge-readback.json", "pr108-checkpoint-readback.json",
                     "triple-results-weighted2-prefix3-cross1-readback.json", "weighted-prefix-v1-readback.json",
                     "PATTERN-PREFIX-V3-RESULT-ANALYSIS.json", "CROSS-EXTENSION-V1-RESULT-ANALYSIS.json",
                     "CROSS-FOLD-PREPARATION-V1-SOURCE-REVIEW.json"]:
            add(update + "/" + name, (ROOT / name).read_bytes())
    status = {
        "recorded_at": datetime.now(timezone.utc).isoformat(), "parent_expected": a.parent,
        "packet": packet, "packet_manifest_sha256": packet_hash, "source_manifest_sha256": source_hash,
        "required_modules": len(names), "required_reports": sum(counts), "dependency_reports": 60, "diagnostic_reports": sum(counts[2:]),
        "diagnostic_only": True, "full_pattern_module_checked": False,
        "prior_full_pattern_failure_receipt_sha256": prior_hash,
        "new_hosted_result_observed": False, "full_pattern_acceptance": False,
        "official_checked": False, "full_root_accepted": False, "publication_ready": False,
        "state_control_or_target_lease_changed": False,
        "interpretation": ("A covers two size facts; B adds the original catalogIndex_bounded theorem. Neither replaces the full 24-theorem Pattern module."
                           if a.version == 1 else
                           "C ends at transposeRaw_bounded; D at transposeIndex_involutive; E at normalizeIndex_mem. These are exact diagnostic prefixes of the unchanged V3 proof and do not replace full 24-theorem Pattern acceptance."
                           if a.version == 2 else
                           "F ends at transposeIndex_no_fixed; G at pattern_bounds; H at representativeFlags_eq. These are exact diagnostic prefixes of the unchanged V4 proof; the full 26-report Pattern module and 191-report bridge remain separately required and unaccepted."
                           if a.version == 3 else
                           "I contains the baseline V4 parity certificate; J contains the reviewed V5 replacement through the same statement. Each has four reports. This paired comparison does not replace the full 26-report Pattern module or 191-report bridge, and no runtime improvement is asserted before the actual result."),
        "mathematical_progress_increment_asserted": False
    }
    if a.version == 4:
        status.update({"paired_baseline_candidate_comparison": True,
                       "full_pattern_reports_still_required": 26, "full_bridge_reports_still_required": 191,
                       "candidate_manifest_sha256": candidate_hash,
                       "prior_prefix_timeout_receipt_sha256": meta(timeout_raw)["sha256"],
                       "side_preparation": fold_folder, "side_preparation_kernel_checked": False,
                       "side_preparation_is_part_of_runtime_request": False,
                       "generic_extension_dependency_accepted_run": 47280414298})
    add(update + "/STATUS.json", encoded(status))
    manifest_path = update + "/MANIFEST.json"
    manifest = {"parent_expected": a.parent, "files": [{"path": n, **meta(d)} for n,d in sorted(payload.items())],
                "self_excluded": manifest_path, "intended_all_paths_new": a.version == 1,
                "workflow_replacement_only": workflow if a.version >= 2 else None,
                "all_nonworkflow_paths_new": True,
                "parent_path_absence_requires_remote_preflight": True}
    add(manifest_path, encoded(manifest))
    out.mkdir()
    transport.mkdir()
    entries, expected = [], []
    for name, data in sorted(payload.items()):
        target = out / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        entries.append({"path": name, "mode": "100644", "type": "blob", "content": data.decode("utf-8")})
        expected.append({"path": name, "mode": "100644", "type": "blob", **meta(data)})
    serialized = json.dumps(entries, ensure_ascii=False)
    chunks = []
    for i, start in enumerate(range(0, len(serialized), 500000)):
        name = f"tree-text-{i:03d}.jsonpart"
        (transport / name).write_text(serialized[start:start + 500000])
        chunks.append(name)
    index = {"parent_expected": a.parent, "entries": len(entries), "text_entries": len(entries),
             "text_chunks": chunks, "blobs": [], "bytes": sum(x["bytes"] for x in expected),
             "manifest_sha256": meta(payload[manifest_path])["sha256"], "packet_manifest_sha256": packet_hash,
             "workflow_added": workflow if a.version == 1 else None,
             "workflow_replacement_only": workflow if a.version >= 2 else None,
             "intended_all_paths_new": a.version == 1, "all_nonworkflow_paths_new": True, "diagnostic_only": True}
    (transport / "index.json").write_bytes(encoded(index))
    (transport / "readback-expected.json").write_bytes(encoded(expected))
    print(json.dumps({k:v for k,v in index.items() if k != "text_chunks"}, indent=2))

if __name__ == "__main__":
    main()
