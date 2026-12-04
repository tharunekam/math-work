#!/usr/bin/env python3
"""Freeze an additive signed-gate launch; make no compiler-acceptance claim."""
from pathlib import PurePosixPath
from datetime import datetime, timezone
import argparse
import base64
import json
import re
from prepare_bridge_update import ROOT, PREFIX, meta, encoded, frozen

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--version", type=int, default=1)
    p.add_argument("--manifest-sha256", required=True)
    p.add_argument("--source-manifest-sha256", required=True)
    p.add_argument("--parent", required=True)
    p.add_argument("--extra", action="append", default=[])
    a = p.parse_args()
    assert a.version in (1, 2)
    assert re.fullmatch(r"[0-9a-f]{40}", a.parent)
    for h in (a.manifest_sha256, a.source_manifest_sha256):
        assert re.fullmatch(r"[0-9a-f]{64}", h)
    packet = f"hosted-lean-signed-gates-v{a.version}"
    source = "c3333-signed-gate-assembly-review" + ("" if a.version == 1 else f"-v{a.version}")
    out = ROOT / f"signed-launch-v{a.version}"
    transport = ROOT / f"signed-launch-transport-v{a.version}"
    assert not out.exists() and not transport.exists()
    payload = {}

    def add(path, data):
        rel = PurePosixPath(path)
        assert not rel.is_absolute() and ".." not in rel.parts and path not in payload
        if not path.endswith((".zip", ".gz")):
            text = data.decode("utf-8")
            assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}", text)
        payload[path] = data

    files = frozen(packet, a.manifest_sha256)
    request = json.loads(files["helper-request.json"])
    modules = request["modules"]
    assert [m["name"] for m in modules] == ["Geometry35", "Sinz35", "Encoding35", "CounterGates35Review", "SignedGateAssembly35Review"]
    assert [len(m["declarations"]) for m in modules] == [23, 7, 7, 6, 11]
    assert len({n for m in modules for n in m["declarations"]}) == 54
    prior_bytes = (ROOT / "bridge-observations/47259166210/recovered/research-helper-receipt.json").read_bytes()
    prior_receipt_sha256 = "5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2"
    assert meta(prior_bytes)["sha256"] == prior_receipt_sha256
    prior = json.loads(prior_bytes)
    ledger = {m["module"]: m for m in prior["compile_ledger"]["modules"]}
    for m in modules[:4]:
        row = ledger[m["name"]]
        assert row["kernel_compile_success"] is True
        assert meta(files["derived/" + m["name"] + ".lean"])["sha256"] == row["source_sha256"]
    for name, data in files.items():
        add(PREFIX + "/" + packet + "/" + name, data)
    workflow = ".github/workflows/c3333-signed-gates.yml"
    add(workflow, files["replay.yml"])
    update = PREFIX + f"/updates/signed-gates-v{a.version}"
    source_files = frozen(source, a.source_manifest_sha256)
    signed_bytes = source_files["SignedGateAssembly35Review.lean"]
    assert signed_bytes == files["derived/SignedGateAssembly35Review.lean"]
    assert meta(signed_bytes)["sha256"] == modules[-1]["sha256"]
    for name, data in source_files.items():
        add(update + "/" + source + "/" + name, data)
    for name in ["prepare_signed_launch.py", "prepare_bridge_update.py", "bridge-v4-readback.json"] + a.extra:
        rel = PurePosixPath(name)
        assert not rel.is_absolute() and ".." not in rel.parts
        f = ROOT / name
        assert f.is_file() and not f.is_symlink()
        add(update + "/" + name, f.read_bytes())
    status = {
        "recorded_at": datetime.now(timezone.utc).isoformat(),
        "parent_expected": a.parent, "packet": packet,
        "packet_manifest_sha256": a.manifest_sha256,
        "source_manifest_sha256": a.source_manifest_sha256,
        "required_modules": 5, "required_reports": 54,
        "previously_compiled_dependency_reports": 43, "new_theorem_reports": 11,
        "previous_dependency_run": 47259166210, "previous_dependency_receipt_sha256": prior_receipt_sha256,
        "new_hosted_execution_observed": False,
        "official_checked": False, "full_root_accepted": False, "publication_ready": False,
        "scope": "Signed literal substitution, local gate arithmetic and conjunction assembly; one exact saved gate.",
        "remaining": ["Weighted-network telescoping", "Constructive fresh auxiliary extension", "Physical interpretation and complete exact-CNF bridge", "Complete kernel certificate connection", "39 other budget orbits"],
        "state_control_or_target_lease_changed": False,
        "other_bridge_packets_or_workflow_changed": False
    }
    add(update + "/STATUS.json", encoded(status))
    manifest_path = update + "/MANIFEST.json"
    manifest = {"parent_expected": a.parent, "files": [{"path": n, **meta(d)} for n, d in sorted(payload.items())],
                "self_excluded": manifest_path, "intended_all_paths_new": a.version == 1,
                "workflow_replacement_only": workflow if a.version > 1 else None,
                "parent_path_absence_requires_remote_publication_preflight": True}
    add(manifest_path, encoded(manifest))
    out.mkdir()
    transport.mkdir()
    entries, expected, blobs = [], [], []
    for name, data in sorted(payload.items()):
        target = out / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        record = meta(data)
        expected.append({"path": name, "mode": "100644", "type": "blob", **record})
        if name.endswith((".zip", ".gz")):
            value = base64.b64encode(data).decode("ascii")
            chunks = []
            for i, start in enumerate(range(0, len(value), 500000)):
                chunk = record["git_blob"] + f"-{i:03d}.base64"
                (transport / chunk).write_text(value[start:start + 500000])
                chunks.append(chunk)
            blobs.append({"path": name, **record, "chunks": chunks})
        else:
            entries.append({"path": name, "mode": "100644", "type": "blob", "content": data.decode("utf-8")})
    serialized = json.dumps(entries, ensure_ascii=False)
    chunks = []
    for i, start in enumerate(range(0, len(serialized), 500000)):
        chunk = f"tree-text-{i:03d}.jsonpart"
        (transport / chunk).write_text(serialized[start:start + 500000])
        chunks.append(chunk)
    index = {"parent_expected": a.parent, "entries": len(expected), "text_entries": len(entries),
             "text_chunks": chunks, "blobs": blobs, "bytes": sum(x["bytes"] for x in expected),
             "manifest_sha256": meta(payload[manifest_path])["sha256"],
             "packet_manifest_sha256": a.manifest_sha256, "intended_all_paths_new": a.version == 1,
             "workflow_path": workflow, "workflow_replacement_only": workflow if a.version > 1 else None}
    (transport / "index.json").write_bytes(encoded(index))
    (transport / "readback-expected.json").write_bytes(encoded(expected))
    print(json.dumps({k: v for k, v in index.items() if k not in ("blobs", "text_chunks")}, indent=2))

if __name__ == "__main__":
    main()
