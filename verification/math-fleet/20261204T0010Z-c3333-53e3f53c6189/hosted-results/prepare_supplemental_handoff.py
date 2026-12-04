#!/usr/bin/env python3
"""Seal actual hosted receipts and separately frozen further bridge work.

This creates additive Git-data payloads only. It does not alter V4, accepted
sources, leases, worker branches, publication state, or remote repositories.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import base64
import gzip
import hashlib
import io
import json
import re
import shutil
import tarfile

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "supplemental-handoff"
TRANSPORT = ROOT / "supplemental-transport"
PREFIX = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189"
BRANCH = "verification/math-fleet/20261204-c3333-53e3f53c6189"
PARENT = "a965ee1ac49aedfb53bac1c8cfe30328cd0778f1"
FROZEN = {
    "c3333-concrete-encoding-review": "8662421f34eff09d1ec26cbfb064fbab1d29fcad179ec6a29395825ca9467cef",
    "c3333-counter-gates-review": "e4acf3aa4ffa41a4a23648913bbcde3d4e931a11e465a6f9337b1f21e7cd7b9d",
    "c3333-counter-network-review": "22b8b87579180959f6221234cb86e720650e00b8a7923b006182670f8434a8e4",
    "c3333-physical-symmetry-review": "1df116be334afb515a4dc1f1518366cd7f492b426b5a50ff0d7ed290394b1e9e",
    "c3333-budget-normalization-review": "0becb2aa9f0f96f2b4d447d57721dc648ed62af2a59c8d2b016b6e41fd9bbe17",
    "c3333-physical-budget-normalization-review": "e04a992633fc9428baf0101be4be61d8e00527144ed9e3550bf31df9695bed93",
    "c3333-pattern-normalization-review": "9a2a45e2c4757daf74dd7a03d62e1abdc95990e195c0f10c48c433e7a496737c",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def metadata(data):
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def ordinary(path):
    assert path.is_file() and not path.is_symlink(), path
    return path.read_bytes()


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def safe_relative(value):
    p = PurePosixPath(value)
    assert not p.is_absolute() and not any(x in ("", ".", "..") for x in value.split("/")) and "\\" not in value
    return p


def manifest_files(folder, expected=None):
    root = ROOT / folder
    raw = ordinary(root / "MANIFEST.json")
    if expected:
        assert sha(raw) == expected, (folder, "manifest identity")
    manifest = json.loads(raw)
    rows = manifest.get("files") or manifest.get("payload_files")
    assert isinstance(rows, list) and rows
    result = {}
    for row in rows:
        rel = str(safe_relative(row["path"]))
        if rel.startswith(folder + "/"):
            rel = rel[len(folder) + 1:]
        path = root / rel
        data = ordinary(path)
        assert len(data) == row["bytes"] and sha(data) == row["sha256"], path
        assert rel not in result
        result[rel] = data
    result["MANIFEST.json"] = raw
    actual = {str(p.relative_to(root)) for p in root.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
    assert actual == set(result), (folder, "unmanifested or missing file", actual ^ set(result))
    return result


def main():
    assert not OUT.exists() and not TRANSPORT.exists(), "Refusing to overwrite sealed output"
    assert sha(ordinary(ROOT / "final-handoff/HANDOFF-MANIFEST.json")) == "5f6b988a8de98fa851ef81b6b4684d63c240a9e081d46a2aba1e7584598081cf"
    assert sha(ordinary(ROOT / "hosted-lean-review-v4/MANIFEST.json")) == "a9f0dd2f768d44db94b82382b68fc0949bbe48dfabbefd614991d162cf93e892"
    results = json.loads(ordinary(ROOT / "hosted-observations/VERIFIED-HOSTED-ARTIFACTS.json"))
    readback = json.loads(ordinary(ROOT / "hosted-observations/lean-47249685853/receipt-readback.json"))
    observer = json.loads(ordinary(ROOT / "hosted-observations/OBSERVER_REVIEW.json"))
    assert results["passed"] and readback["passed"]
    assert observer.get("all_controls_passed") is True, "Independent observer review required"
    payload = {}

    def add(relative, data):
        safe_relative(relative)
        assert relative not in payload
        if not relative.endswith((".gz", ".zip")):
            content = data.decode("utf-8")
            assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}", content), relative
        payload[relative] = data

    packet_rows = []
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w", format=tarfile.PAX_FORMAT) as archive:
        for folder, expected in FROZEN.items():
            files = manifest_files(folder, expected)
            packet_rows.append({"folder": folder, "manifest_sha256": sha(files["MANIFEST.json"]),
                                "files": len(files), "bytes": sum(map(len, files.values()))})
            for name, data in sorted(files.items()):
                data.decode("utf-8")
                assert not re.search(rb"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]", data)
                info = tarfile.TarInfo(folder + "/" + name)
                info.size = len(data)
                info.mode = 0o644
                info.mtime = 0
                archive.addfile(info, io.BytesIO(data))
    packed = gzip.compress(stream.getvalue(), compresslevel=9, mtime=0)
    add("further-bridges/source-packets.tar.gz", packed)
    add("further-bridges/PACKETS.json", json_bytes({
        "kind": "frozen_further_bridge_sources", "packets": packet_rows,
        "archive": metadata(packed), "new_lean_theorems": 136,
        "new_lean_compilation_status_at_assembly": "not_yet_executed",
        "external_counter_network_has_lean_module": False,
        "official_checked": False, "full_root_accepted": False,
    }))
    observations = ROOT / "hosted-observations"
    for path in sorted(observations.rglob("*")):
        if not path.is_file() or "__pycache__" in path.parts:
            continue
        # The large ZIP's exact compact proof and CNF already exist in permanent
        # Git at PARENT. All member hashes, small members and the core are kept.
        if path.name == "c3333-hosted-certificate-47235994808.zip":
            continue
        add("hosted-results/" + str(path.relative_to(observations)), ordinary(path))
    for name in ("recover_hosted_receipt.py", "verify_hosted_artifacts.py", "prepare_supplemental_handoff.py"):
        add("hosted-results/" + name, ordinary(ROOT / name))

    bridges = manifest_files("hosted-lean-bridges-v1", "b3ce29356a326a520a3bc244e8291985e2405376d93a1c249f20a94599830b7a")
    for name, data in bridges.items():
        add("hosted-lean-bridges-v1/" + name, data)
    request = json.loads(bridges["helper-request.json"])
    assert len(request["modules"]) == 12
    assert sum(len(x["declarations"]) for x in request["modules"]) == 189

    status = {
        "recorded_at": datetime.now(timezone.utc).isoformat(),
        "prior_evidence_commit": PARENT, "branch": BRANCH,
        "prior_packet_git_objects_read_back": 143, "prior_packet_bytes": 41_943_905,
        "conditional_lean": {"run_id": 47249685853, "job_id": 144761923408,
                             "completed_successfully": True, "modules": 10, "axiom_reports": 69,
                             "receipt_sha256": "01ba7a25c60f2d254f82a4d0d329ffd3f8dbe1931fca8aaf71bf0f1265416a40"},
        "external_certificate": {"run_id": 47235994808, "artifact_id": 15789153811,
                                 "completed_successfully": True, "raw_and_compact_accepted": True,
                                 "scope": "Strengthened C3333X3 finite CNF only"},
        "new_helper_request": {"modules": 12, "theorem_reports": 189, "new_theorems": 136,
                               "includes_previously_checked_dependencies": 53,
                               "hosted_result_at_assembly": "not_yet_executed"},
        "official_checked": False, "full_root_accepted": False, "publication_ready": False,
        "remaining_obligations": ["Full physical-to-exact-strengthened-CNF interpretation",
                                   "Kernel connection to complete certificate",
                                   "Other 39 budget orbits"],
        "worker_lease_owned": False, "state_or_control_mutations": False,
    }
    add("VERIFIED-STATUS.json", json_bytes(status))
    readme = """# Verified C3333 progress and further bridge request

The exact packet at `a965ee1ac49aedfb53bac1c8cfe30328cd0778f1` is preserved.
Its 143 Git objects were read back with exact size, mode and blob identities
(41,943,905 bytes). Historical prelaunch status files remain unchanged.

## Actual completed checks

- [Lean run 47249685853](https://github.com/tharunekam/math-work/actions/runs/47249685853)
  compiled all ten conditional helper modules. All 69 axiom reports contain
  only permitted standard axioms. The exact raw receipt, timestamped job log,
  raw run/job identities, complete 1,775,007-byte artifact ZIP, source/output
  hash review and independent receipt-observer review are in `hosted-results/`.
- [External certificate run 47235994808](https://github.com/tharunekam/math-work/actions/runs/47235994808)
  reconstructed the exact finite CNF, rejected the false-proof control, and
  accepted both the raw proof and compact proof with pinned, unmodified
  drat-trim. The actual receipt and all artifact member hashes are retained.
  Its compact proof and full CNF exactly match the permanently saved files
  under `certificates/main-c3333/`; the input core is also preserved as gzip.

The run/job-level Lean metadata says completed/success. Its returned step
summary is partial; acceptance is established using the exact compilation
ledger, matching artifact outputs, raw receipt and pinned identities. No claim
of independently verified success for every individual metadata step is made.

## New proof sources

`further-bridges/source-packets.tar.gz` preserves seven separately frozen,
manifested packets: concrete catalog encoding, counter gates, exact external
counter-network arithmetic, physical symmetries, forty-case budget
normalization, physical budget transport, and northwest pattern normalization.
The six Lean modules add 136 theorem bodies. Their historical source packet
statuses remain uncompiled until a later genuine receipt establishes success.
The counter-network packet is external arithmetic evidence and contains no
Lean network theorem.

`hosted-lean-bridges-v1/` requests a new bounded check of those six modules plus
their six previously checked dependencies: twelve modules and 189 requested
axiom reports. This additive commit triggers only the distinct bridge workflow;
it does not rerun or replace the successful original helper request.

## Remaining mathematical and publication work

These are conditional helper proofs and a strengthened finite subcase result.
Full physical interpretation, the complete kernel certificate connection, and
the other 39 budget orbits remain separate obligations. No full A214294 result,
official checker acceptance, publisher marker or target lease is asserted.

Existing upstream MO341854 PR177886 and MO503885 PR179759 retain their original
publication owner and exact proof identities. Their accepted proofs and raw
official receipts are already in math-work. The body refresh drafts remain
under `publication/body-repairs/` for the current owner to reconcile; they have
not been applied by this verification branch.
"""
    add("VERIFIED-RESULTS.md", readme.encode())
    inventory = {"created_at": status["recorded_at"], "parent_expected": PARENT,
                 "root_prefix": PREFIX, "files": [{"path": name, **metadata(data)} for name, data in sorted(payload.items())],
                 "self_excluded": "SUPPLEMENT-MANIFEST.json", "remote_write_asserted": False}
    add("SUPPLEMENT-MANIFEST.json", json_bytes(inventory))

    OUT.mkdir()
    TRANSPORT.mkdir()
    entries, blobs, expected = [], [], []
    for relative, data in sorted(payload.items()):
        path = OUT / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        remote = PREFIX + "/" + relative
        meta = metadata(data)
        expected.append({"path": remote, "mode": "100644", "type": "blob", **meta})
        if relative.endswith((".gz", ".zip")):
            encoded = base64.b64encode(data).decode("ascii")
            chunks = []
            for i, offset in enumerate(range(0, len(encoded), 500_000)):
                name = meta["git_blob"] + f"-{i:03d}.base64"
                (TRANSPORT / name).write_text(encoded[offset:offset + 500_000])
                chunks.append(name)
            blobs.append({"path": remote, **meta, "chunks": chunks})
        else:
            entries.append({"path": remote, "mode": "100644", "type": "blob", "content": data.decode("utf-8")})
    workflow = bridges["replay.yml"]
    workflow_path = ".github/workflows/c3333-independent-bridges.yml"
    entries.append({"path": workflow_path, "mode": "100644", "type": "blob", "content": workflow.decode()})
    expected.append({"path": workflow_path, "mode": "100644", "type": "blob", **metadata(workflow)})
    text_data = json.dumps(entries, ensure_ascii=False)
    (TRANSPORT / "tree-text.json").write_text(text_data)
    text_chunks = []
    for i, offset in enumerate(range(0, len(text_data), 500_000)):
        name = f"tree-text-{i:03d}.jsonpart"
        (TRANSPORT / name).write_text(text_data[offset:offset + 500_000])
        text_chunks.append(name)
    index = {"parent_expected": PARENT, "root_prefix": PREFIX, "branch": BRANCH,
             "blobs": blobs, "text_entries": len(entries), "text_chunks": text_chunks,
             "files": len(expected), "total_bytes": sum(row["bytes"] for row in expected),
             "manifest_sha256": sha(payload["SUPPLEMENT-MANIFEST.json"])}
    (TRANSPORT / "readback-expected.json").write_bytes(json_bytes(expected))
    (TRANSPORT / "index.json").write_bytes(json_bytes(index))
    print(json.dumps({k: v for k, v in index.items() if k not in ("blobs", "text_chunks")}, indent=2))


if __name__ == "__main__":
    main()
