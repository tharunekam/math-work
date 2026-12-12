#!/usr/bin/env python3
"""Authenticate this failed run, without promoting it to kernel acceptance."""

from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import subprocess
import sys
import tarfile
import zipfile

BASE = Path(__file__).resolve().parent
REPO = BASE.parents[4]
SOURCE = "c53b13c5ec962c95b566b3cf26dac09b2c7ce75a"
RUN = 48908295749
JOB = 150416818979
ARTIFACT = 16587469272
ZIP_SHA = "277889ce8593e49ce3496e9c5aa49debd01b0e4716bb1634d9d59781ef4f3bc3"
ZIP_BYTES = 70270601


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def save(name, value):
    (BASE / name).write_text(json.dumps(value, indent=2) + "\n")


def digest_stream(stream):
    h = hashlib.sha256()
    size = 0
    while chunk := stream.read(1024 * 1024):
        h.update(chunk)
        size += len(chunk)
    return size, h.hexdigest()


def safe_relative(name):
    p = PurePosixPath(name)
    assert not p.is_absolute() and ".." not in p.parts and "\\" not in name, name
    return p


def parse_messages(raw):
    return [json.loads(line) for line in raw.decode().splitlines() if line.strip()]


def main():
    zip_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
        "/workspace/scratch/cd5ec1af1acf/endpoint-full-timeout-48908295749.zip")
    with zip_path.open("rb") as stream:
        zip_size, zip_hash = digest_stream(stream)
    assert (zip_size, zip_hash) == (ZIP_BYTES, ZIP_SHA)
    run = json.loads((BASE / "run.json").read_text())
    jobs = json.loads((BASE / "jobs.json").read_text())["jobs"]
    artifact = json.loads((BASE / "artifacts.json").read_text())["artifacts"][0]
    assert run["id"] == RUN and run["head_sha"] == SOURCE
    assert run["status"] == "completed" and run["conclusion"] == "failure"
    assert len(jobs) == 1 and jobs[0]["id"] == JOB and jobs[0]["head_sha"] == SOURCE
    assert jobs[0]["conclusion"] == "failure" and jobs[0]["run_id"] == RUN
    assert artifact["id"] == ARTIFACT and artifact["expired"] is False
    assert artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA
    assert artifact["workflow_run"]["id"] == RUN
    assert artifact["workflow_run"]["head_sha"] == SOURCE
    controls = BASE / "frozen-controls"
    control_manifest = json.loads((controls / "manifest.json").read_text())
    assert control_manifest["source_commit"] == SOURCE
    for item in control_manifest["files"]:
        raw = (controls / item["name"]).read_bytes()
        assert len(raw) == item["bytes"] and sha(raw) == item["sha256"]
        assert blob(raw) == item["git_blob"]
        original = subprocess.check_output(["git", "show", SOURCE + ":" + item["path"]], cwd=REPO)
        assert original == raw, item["path"]
    request_raw = (controls / "request.json").read_bytes()
    request = json.loads(request_raw)
    assert sha((controls / "source-inventory.json").read_bytes()) == request["inventory_sha256"]
    assert len(request["modules"]) == 30
    assert sum(item["strict"] for item in request["modules"]) == 18
    assert len(request["audits"]) == 8
    assert request["kernel_modules"] == ["UnitaryEndpointExclusions", "UnitaryNextSeedBounds"]
    members = []
    object_manifest = []
    source_manifest = []
    command_manifest = []
    inherited = []
    extracted = BASE / "artifact"
    extracted.mkdir(exist_ok=True)
    with zipfile.ZipFile(zip_path) as z:
        infos = z.infolist()
        assert len(infos) == 104 and len({i.filename for i in infos}) == 104
        for info in infos:
            relative = safe_relative(info.filename)
            assert not info.is_dir()
            with z.open(info) as stream:
                size, digest = digest_stream(stream)
            assert size == info.file_size
            members.append({"path": info.filename, "bytes": size, "sha256": digest,
                            "zip_crc32": format(info.CRC, "08x")})
            if info.filename != "native-objects.tar.gz":
                assert size < 2 * 1024 * 1024
                destination = extracted.joinpath(*relative.parts)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(z.read(info))
        receipt_raw = z.read("receipt.json")
        receipt = json.loads(receipt_raw)
        assert receipt["status"] == "failed" and receipt["success"] is False
        assert receipt["independent_leanchecker_run"] is False
        assert receipt["official_stock_verdict"] is None
        assert receipt["request_sha256"] == sha(request_raw)
        assert z.read("request.json") == request_raw
        expected_heads = {"evidence": SOURCE, "formal": request["formal_commit"],
                          "canonical": request["canonical_commit"], "mathlib": request["mathlib_commit"]}
        assert receipt["heads"] == expected_heads
        assert request["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        assert request["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        assert request["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
        assert receipt["lean_version"] == z.read("lean-version.txt").decode().strip()
        assert "version 4.33.1," in receipt["lean_version"]
        assert request["lean_commit"] in receipt["lean_version"]
        assert z.read("setup.exit").strip() == b"0"
        formal = z.read("formal-1052.lean")
        assert sha(formal) == request["formal_source"]["sha256"]
        assert blob(formal) == request["formal_source"]["git_blob"]
        assert len(receipt["sources"]) == 30
        for entry, observed in zip(request["modules"], receipt["sources"], strict=True):
            module = entry["module"]
            path = "sources/" + module.replace(".", "/") + ".lean"
            raw = z.read(path)
            assert sha(raw) == entry["sha256"] and blob(raw) == entry["git_blob"], module
            assert observed == {**entry, "bytes": len(raw)}, module
            if entry["repository"] == "evidence":
                original = subprocess.check_output(["git", "show", SOURCE + ":" + entry["path"]], cwd=REPO)
            else:
                assert entry["repository"] == "canonical"
                original = subprocess.check_output(["git", "cat-file", "blob", entry["git_blob"]], cwd=REPO)
            assert original == raw, module
            source_manifest.append({**observed, "artifact_path": path, "full_bytes_checked": True})
        audit_raw = z.read("sources/EndpointAuditA0bd.lean")
        assert audit_raw == (controls / "type-audit.lean").read_bytes()
        assert sha(audit_raw) == request["type_audit"]["sha256"]
        audit_source = audit_raw.decode()
        assert len(re.findall(r"^#check \(", audit_source, re.M)) == 8
        assert re.findall(r"^#print axioms (\S+)", audit_source, re.M) == request["audits"]
        assert len(re.findall(r"Erdos1052\.IsUnitaryPerfect n →", audit_source)) == 8
        assert len(re.findall(r"p\.Prime ∧ p ≠ 2 ∧ p \^ 2 ∣ n ↔ p = 53", audit_source)) == 8
        assert len(receipt["commands"]) == 32
        cwd = "/home/runner/work/math-work/math-work/formal"
        expected_commands = [("build-original-1052", ["lake", "build", request["formal_build_target"]], False)]
        for entry in request["modules"]:
            relative = entry["module"].replace(".", "/")
            args = ["lake", "env", "lean", "-j1", "-DElab.async=false", "--json"]
            if entry["strict"]:
                args.append("-DwarningAsError=true")
            args += ["-o", cwd + "/.lake/build/lib/lean/" + relative + ".olean", relative + ".lean"]
            expected_commands.append(("compile-" + entry["module"], args, entry["strict"]))
        expected_commands.append(("fresh-type-and-axiom-audit", ["lake", "env", "lean", "-j1",
            "-DElab.async=false", "-DwarningAsError=true", "--json", "EndpointAuditA0bd.lean"], True))
        for rec, (label, argv, strict) in zip(receipt["commands"], expected_commands, strict=True):
            assert rec["label"] == label and rec["argv"] == argv and rec["cwd"] == cwd
            assert rec["exit_code"] == 0 and rec["elapsed_seconds"] >= 0
            stdout, stderr = z.read(label + ".stdout"), z.read(label + ".stderr")
            assert sha(stdout) == rec["stdout_sha256"] and sha(stderr) == rec["stderr_sha256"]
            messages = [] if label == "build-original-1052" else parse_messages(stdout) + parse_messages(stderr)
            assert not [m for m in messages if m.get("severity") == "error"]
            warnings = [m for m in messages if m.get("severity") == "warning"]
            assert not strict or not warnings, label
            if strict and label.startswith("compile-"):
                assert stdout == stderr == b"", label
            if warnings:
                inherited.append({"label": label, "warnings": warnings})
            command_manifest.append({**rec, "strict_warning_policy": strict,
                                     "observed_warning_count": len(warnings), "actual_output_bytes_checked": True})
        assert inherited == receipt["inherited_diagnostics"]
        audit_messages = parse_messages(z.read("fresh-type-and-axiom-audit.stdout"))
        assert len(audit_messages) == 16
        assert all(m["severity"] == "information" for m in audit_messages)
        checked_types = {}
        observed_axioms = {}
        for name, item in zip(request["audits"], audit_messages[:8], strict=True):
            data = str(item["data"])
            assert name + " :" in data and "Erdos1052.IsUnitaryPerfect n" in data
            assert "p ^ 2 ∣ n ↔ p = 53" in data
            checked_types[name] = data
        for item in audit_messages[8:]:
            found = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", item["data"])
            assert found
            observed_axioms[found.group(1)] = sorted(x.strip() for x in found.group(2).split(","))
        assert set(observed_axioms) == set(request["audits"])
        assert all(v == ["Classical.choice", "Quot.sound", "propext"] for v in observed_axioms.values())
        assert receipt["axioms"] == observed_axioms
        assert len(receipt["objects"]) == 62
        expected_objects = {x["path"]: x for x in receipt["objects"]}
        assert len(expected_objects) == 62
        archive = receipt["object_archive"]
        archive_member = next(m for m in members if m["path"] == "native-objects.tar.gz")
        assert archive["path"] == "native-objects.tar.gz"
        assert archive["bytes"] == archive_member["bytes"] and archive["sha256"] == archive_member["sha256"]
        with z.open("native-objects.tar.gz") as compressed:
            with tarfile.open(fileobj=compressed, mode="r|gz") as tar:
                seen = set()
                for member in tar:
                    safe_relative(member.name)
                    assert member.isfile() and member.name not in seen
                    seen.add(member.name)
                    expected = expected_objects[member.name]
                    stream = tar.extractfile(member)
                    assert stream is not None
                    size, digest = digest_stream(stream)
                    assert size == member.size == expected["bytes"]
                    assert digest == expected["sha256"], member.name
                    object_manifest.append({**expected, "actual_archived_bytes_checked": True})
                assert seen == set(expected_objects)
        assert sum(p.endswith(".olean") for p in expected_objects) == 30
        assert "SuccessorExclusions.olean.private" in expected_objects
        for entry in request["modules"]:
            assert entry["module"].replace(".", "/") + ".olean" in expected_objects
        expected_kernel = ["lake", "env", receipt["binaries"]["leanchecker"]["path"],
                           "--fresh", "-v", "UnitaryEndpointExclusions"]
        assert receipt["error"] == {"type": "TimeoutExpired",
            "message": "Command '" + str(expected_kernel) + "' timed out after 600 seconds"}
        assert not any(c["label"].startswith("kernel-") for c in receipt["commands"])
        assert not any(name.startswith("kernel-") for name in z.namelist())
        log = (BASE / "job.log").read_text()
        assert "subprocess.TimeoutExpired" in log and receipt["error"]["message"] in log
        assert "Terminate orphan process:" in log and "(leanchecker)" in log
    save("zip-member-manifest.json", members)
    save("native-object-manifest.json", object_manifest)
    save("source-authentication.json", source_manifest)
    save("command-authentication.json", command_manifest)
    save("type-and-axiom-audit.json", {"checked_types": checked_types, "axioms": observed_axioms})
    save("archive-reference.json", {
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT,
        "artifact_url": f"https://github.com/tharunekam/math-work/actions/runs/{RUN}/artifacts/{ARTIFACT}",
        "zip_bytes": zip_size, "zip_sha256": zip_hash, "zip_local_cache": str(zip_path),
        "native_archive": archive, "zip_members": len(members), "native_objects": len(object_manifest),
        "small_members_preserved": len(members) - 1,
        "large_native_archive_preserved_in_original_zip_only": True})
    review = {
        "schema": "e1052-endpoint-full-replay-timeout-review-v1",
        "reviewer": "sess-20261211-2244-a0bd/audit_swarm", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT,
        "outcome": "AUTHENTICATED_FAILURE_FIRST_FRESH_KERNEL_TIMEOUT",
        "proof_accepted": False, "independent_leanchecker_success": False,
        "official_stock_verdict": None, "registered_parent_claimed": False,
        "zip": {"bytes": zip_size, "sha256": zip_hash, "members": len(members)},
        "native_archive": archive, "native_object_count": len(object_manifest),
        "native_object_bytes_independently_hashed": sum(o["bytes"] for o in object_manifest),
        "source_count": len(source_manifest), "exact_source_bindings_pass": True,
        "actual_native_object_bytes_match_receipt": True,
        "heads": expected_heads, "lean_version": receipt["lean_version"],
        "completed_zero_exit_commands": len(command_manifest),
        "completed_command_seconds": round(sum(c["elapsed_seconds"] for c in command_manifest), 3),
        "strict_quiet_module_count": 18, "unchanged_default_policy_module_count": 12,
        "inherited_warning_count": sum(len(d["warnings"]) for d in inherited),
        "inherited_warning_labels": [d["label"] for d in inherited],
        "fresh_explicit_type_checks": 8, "standard_only_axiom_reports": 8,
        "failed_kernel": {"argv": expected_kernel, "timeout_seconds": 600,
            "exit_code": None, "recorded_in_commands": False,
            "partial_stdout_stderr_archived": False,
            "exception": receipt["error"], "job_cleanup_found_orphan_leanchecker": True},
        "second_kernel": {"module": "UnitaryNextSeedBounds", "status": "NOT_REACHED"},
        "limits": ["All 32 completed commands passed, but both required fresh kernel replays have not passed.",
            "Native bytes were streamed and hashed independently; they were not independently kernel-checked by this reviewer.",
            "The original driver lost the timed-out command's partial output and did not append its command receipt.",
            "No proof, source, active driver, request, workflow, authenticator, Git ref, or ownership ledger was modified."]}
    save("review.json", review)
    print(json.dumps({"outcome": review["outcome"], "review_sha256": sha((BASE / "review.json").read_bytes()),
                      "objects": len(object_manifest), "sources": len(source_manifest), "completed_commands": len(command_manifest)}))


if __name__ == "__main__":
    main()
