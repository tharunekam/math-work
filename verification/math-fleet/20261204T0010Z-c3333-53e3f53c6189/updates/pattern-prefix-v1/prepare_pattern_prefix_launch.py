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
    a = p.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}", a.parent)
    packet = "hosted-lean-pattern-prefix-v1"
    source = "c3333-pattern-prefix-diagnostic-v1"
    packet_hash = "d8052875aeed044e5513a34414aae595634a041518d9797e5d080ae10d77ab28"
    source_hash = "5f4a6514c6e11bb89141c2d3b8534acbb7a2fd5af2a43b5de2e3371962d5f24c"
    files, source_files = frozen(packet, packet_hash), frozen(source, source_hash)
    request = json.loads(files["helper-request.json"])
    names = ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixAReview", "PatternPrefixBReview"]
    modules = request["modules"]
    assert [m["name"] for m in modules] == names
    assert [len(m["declarations"]) for m in modules] == [23, 37, 2, 3]
    assert len({n for m in modules for n in m["declarations"]}) == 65
    assert request["diagnostic_only"] is True and request["full_pattern_module_checked"] is False
    prior_bytes = (ROOT / "bridge-observations/47266297729/recovered/research-helper-receipt.json").read_bytes()
    prior_hash = "dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984"
    assert meta(prior_bytes)["sha256"] == prior_hash
    prior = json.loads(prior_bytes)
    ledger = {r["module"]: r for r in prior["compile_ledger"]["modules"]}
    assert prior["helper_check_passed"] is False
    for name in names[:2]:
        assert ledger[name]["kernel_compile_success"] is True
        assert meta(files["derived/" + name + ".lean"])["sha256"] == ledger[name]["source_sha256"]
    for m in modules[2:]:
        name = m["name"] + ".lean"
        assert source_files[name] == files["derived/" + name]
        assert meta(source_files[name])["sha256"] == m["sha256"]
    out, transport = ROOT / "pattern-prefix-launch-v1", ROOT / "pattern-prefix-transport-v1"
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
    update = PREFIX + "/updates/pattern-prefix-v1"
    for name, data in source_files.items():
        add(update + "/" + source + "/" + name, data)
    for name in ["prepare_pattern_prefix_launch.py", "prepare_bridge_update.py",
                 "w10-merge-readback.json", "w10-checkpoint-readback.json",
                 "PATTERN-PREFIX-CLOSING-REVIEW.json"]:
        add(update + "/" + name, (ROOT / name).read_bytes())
    status = {
        "recorded_at": datetime.now(timezone.utc).isoformat(), "parent_expected": a.parent,
        "packet": packet, "packet_manifest_sha256": packet_hash, "source_manifest_sha256": source_hash,
        "required_modules": 4, "required_reports": 65, "dependency_reports": 60, "diagnostic_reports": 5,
        "diagnostic_only": True, "full_pattern_module_checked": False,
        "prior_full_pattern_failure_receipt_sha256": prior_hash,
        "new_hosted_result_observed": False, "full_pattern_acceptance": False,
        "official_checked": False, "full_root_accepted": False, "publication_ready": False,
        "state_control_or_target_lease_changed": False,
        "interpretation": "A covers two size facts; B adds the original catalogIndex_bounded theorem. Neither replaces the full 24-theorem Pattern module."
    }
    add(update + "/STATUS.json", encoded(status))
    manifest_path = update + "/MANIFEST.json"
    manifest = {"parent_expected": a.parent, "files": [{"path": n, **meta(d)} for n,d in sorted(payload.items())],
                "self_excluded": manifest_path, "intended_all_paths_new": True,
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
             "workflow_added": workflow, "intended_all_paths_new": True, "diagnostic_only": True}
    (transport / "index.json").write_bytes(encoded(index))
    (transport / "readback-expected.json").write_bytes(encoded(expected))
    print(json.dumps({k:v for k,v in index.items() if k != "text_chunks"}, indent=2))

if __name__ == "__main__":
    main()
