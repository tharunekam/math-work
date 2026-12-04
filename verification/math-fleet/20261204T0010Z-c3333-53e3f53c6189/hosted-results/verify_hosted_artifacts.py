#!/usr/bin/env python3
"""Bind downloaded real Actions artifacts to their exact receipt bytes.

This performs local integrity and provenance checks, not a fresh Lean or DRAT
execution. Large certificate files are streamed and not extracted again.
"""
from pathlib import Path, PurePosixPath
import gzip
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parent
BASE = ROOT / "hosted-observations"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inspect_zip(name, expected, output):
    path = BASE / name
    assert sha(path.read_bytes()) == expected, "Artifact ZIP digest mismatch"
    rows = []
    output.mkdir(exist_ok=True)
    with zipfile.ZipFile(path) as archive:
        assert len(archive.infolist()) <= 200
        assert sum(x.file_size for x in archive.infolist()) <= 100_000_000
        seen = set()
        for entry in archive.infolist():
            rel = PurePosixPath(entry.filename)
            assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in entry.filename
            assert not entry.is_dir() and entry.filename not in seen
            seen.add(entry.filename)
            h = hashlib.sha256()
            count = 0
            with archive.open(entry) as source:
                while chunk := source.read(1_048_576):
                    h.update(chunk)
                    count += len(chunk)
            assert count == entry.file_size
            rows.append({"path": entry.filename, "bytes": count, "sha256": h.hexdigest()})
            if entry.file_size < 1_000_000 and "/" not in entry.filename:
                (output / entry.filename).write_bytes(archive.read(entry))
    return path, rows


def main():
    lean_out = BASE / "lean-artifact"
    lean_zip, lean_rows = inspect_zip(
        "c3333-hosted-lean-47249685853.zip",
        "8f2f155af411f042c7718c7a3be662bae7e322fd28e240b434c48671060d08f6", lean_out)
    raw = (BASE / "lean-47249685853/research-helper-receipt.json").read_bytes()
    receipt = json.loads(raw)
    table = {r["path"]: r for r in lean_rows}
    with zipfile.ZipFile(lean_zip) as archive:
        assert archive.read("research-helper-receipt.json") == raw
        assert archive.read("final-receipt.stdout.log") == raw
        previous = json.loads(archive.read("research-helper-receipt.before-finalizer.json"))
        changed = [key for key in set(previous) | set(receipt) if previous.get(key) != receipt.get(key)]
        assert changed == ["created_utc"], changed
        assert archive.read("helper-request.json") == (ROOT / "hosted-lean-review-v4/helper-request.json").read_bytes()
        assert json.loads(archive.read("compile-ledger.json")) == receipt["compile_ledger"]
        for row in receipt["compile_ledger"]["modules"] + [receipt["compile_ledger"]["audit"]]:
            name = row["module"]
            source = "A214294IndependentHelperAudit.lean" if name == "A214294IndependentHelperAudit" else "source/" + name + ".lean"
            assert table[source]["sha256"] == row["source_sha256"]
            assert table["build/" + name + ".olean"]["sha256"] == row["olean_sha256"]
            assert table[name + ".jsonl"]["sha256"] == row["stdout_sha256"]
            assert table[name + ".stderr.log"]["sha256"] == row["stderr_sha256"]
    lean_result = {
        "artifact_id": 15800285129, "workflow_run_id": 47249685853,
        "zip_bytes": lean_zip.stat().st_size, "zip_sha256": sha(lean_zip.read_bytes()),
        "exact_console_receipt_matches_final_artifact": True,
        "pre_finalizer_receipt_difference_fields": changed,
        "request_bytes_match_frozen_v4": True,
        "all_11_source_olean_stdout_stderr_hashes_match_receipt": True,
        "compile_ledger_exactly_matches": True, "files": lean_rows,
        "official_checked": False, "full_root_accepted": False,
    }
    (lean_out / "download-readback.json").write_text(json.dumps(lean_result, indent=2) + "\n")

    cert_out = BASE / "archive-artifact"
    cert_zip, cert_rows = inspect_zip(
        "c3333-hosted-certificate-47235994808.zip",
        "89eed070afd5d634fe0fe2a4dfda8fc0539984ddc432f847e48052e67fd45c58", cert_out)
    cert = json.loads((cert_out / "hosted-receipt.json").read_bytes())
    table = {r["path"]: r for r in cert_rows}
    manifest = json.loads((cert_out / "MANIFEST.json").read_bytes())
    for row in manifest["files"]:
        assert table[row["path"]] == row
    assert len(manifest["files"]) + 1 == len(table)
    assert cert["verified"] is True and cert["official_checked"] is False
    assert cert["kernel_checked"] is False and cert["full_root_solved"] is False
    assert cert["evidence_commit"] == "0c833a904e51302f102718fe1b4fc91989b8b949"
    assert cert["checker_revision"] == "2e3b2dc0ecf938addbd779d42877b6ed69d9a985"
    assert cert["checker_source_modified"] is False
    assert cert["run_id"] == "47235994808"
    commands = {row["name"]: row for row in cert["commands"]}
    assert commands["negative-control"]["exit_code"] == 1
    for name, row in commands.items():
        assert row["stopped_for"] is None
        if name != "negative-control":
            assert row["exit_code"] == 0
    assert table["complete-c3333.cnf"]["sha256"] == cert["cnf_sha256"] == "83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a"
    assert table["addition-only.drat"]["sha256"] == cert["compact_drat_sha256"] == "5ea3a4cc31f834b9f7b0d08085c5423f951d781f4505062802b30da10172badf"
    with zipfile.ZipFile(cert_zip) as archive:
        core = archive.read("input-core.cnf")
        (cert_out / "input-core.cnf.gz").write_bytes(gzip.compress(core, compresslevel=9, mtime=0))
    cert_result = {
        "artifact_id": 15789153811, "workflow_run_id": 47235994808,
        "zip_bytes": cert_zip.stat().st_size, "zip_sha256": sha(cert_zip.read_bytes()),
        "all_manifest_members_match": True, "negative_control_rejected": True,
        "raw_and_compact_check_commands_succeeded": True,
        "cnf_and_compact_proof_match_permanent_git_packet": True,
        "files": cert_rows,
        "large_files_hashed_not_extracted": ["addition-only.drat", "complete-c3333.cnf"],
        "input_core_preserved_as_gzip": True,
        "official_checked": False, "full_root_accepted": False,
    }
    (cert_out / "download-readback.json").write_text(json.dumps(cert_result, indent=2) + "\n")
    result = {
        "kind": "actual_hosted_artifact_integrity_review", "passed": True,
        "source_sha256": sha(Path(__file__).read_bytes()),
        "lean_artifact": {k: v for k, v in lean_result.items() if k != "files"},
        "external_certificate_artifact": {k: v for k, v in cert_result.items() if k != "files"},
        "fresh_checker_executed_by_this_reader": False,
        "official_checked": False, "full_root_accepted": False,
        "scope": "Integrity of real downloaded Actions artifacts and their exact successful conditional-helper and external finite-CNF receipts.",
    }
    (BASE / "VERIFIED-HOSTED-ARTIFACTS.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
