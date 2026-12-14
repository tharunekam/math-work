#!/usr/bin/env python3
"""Authenticate the original failed endpoint ZIP. Does not rerun Lean or relabel failure."""
import argparse, hashlib, io, json, pathlib, re, tarfile, zipfile

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def verify(zip_path, request_path, commands_path):
    raw = pathlib.Path(zip_path).read_bytes()
    assert len(raw) == 70270189
    assert digest(raw) == "230f2dbed513305097df03b4cf71f586c06c7ba3df196e72466ee8b4aa6a7609"
    z = zipfile.ZipFile(io.BytesIO(raw))
    names = z.namelist()
    assert len(names) == len(set(names)) == 106
    assert all(not n.startswith("/") and ".." not in pathlib.PurePosixPath(n).parts for n in names)
    members = []
    for name in names:
        data = z.read(name)
        members.append({"path": name, "bytes": len(data), "sha256": digest(data)})
    request_raw = z.read("request.json")
    assert request_raw == pathlib.Path(request_path).read_bytes()
    assert blob(request_raw) == "9fcdfefdba9bd877892af0b4428ef52fff0257f3"
    request = json.loads(request_raw)
    receipt_raw = z.read("receipt.json")
    receipt = json.loads(receipt_raw)
    assert receipt["schema"] == "e1052-original-endpoints-a0bd-v1"
    assert receipt["session"] == "sess-20261211-2244-a0bd"
    assert receipt["status"] == "failed" and receipt["success"] is False
    assert receipt["official_stock_verdict"] is None
    assert receipt["independent_leanchecker_run"] is False
    assert receipt["heads"] == {
        "evidence": "799c7dd7f2886677f1eb020a5b80d16c00c88f06",
        "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "canonical": "c402d45437f2f11cb720807e8a6cdc48af5c9553",
        "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    }
    assert receipt["request_sha256"] == digest(request_raw)
    assert len(receipt["sources"]) == len(request["modules"]) == 30
    source_rows = []
    for declared, source in zip(request["modules"], receipt["sources"], strict=True):
        assert {k:v for k,v in source.items() if k != "bytes"} == declared
        path = "sources/" + source["module"].replace(".", "/") + ".lean"
        data = z.read(path)
        assert (len(data), digest(data), blob(data)) == (source["bytes"], source["sha256"], source["git_blob"])
        source_rows.append({"module": source["module"], "path": path, "bytes": len(data),
                            "sha256": digest(data), "git_blob": blob(data)})
    formal = z.read("formal-1052.lean")
    assert digest(formal) == request["formal_source"]["sha256"]
    assert blob(formal) == request["formal_source"]["git_blob"]
    audit_source = z.read("sources/EndpointAuditA0bd.lean")
    assert digest(audit_source) == "64c5677632c705ab078c8ed1d8e226b654613a8bd50c3a9e738b5e4fcd6ea22b"
    assert blob(audit_source) == "d42f43505f749baf4b6fda39cdc56ba6b1a70007"
    commands = receipt["commands"]
    assert commands == json.loads(pathlib.Path(commands_path).read_text())
    assert len(commands) == 33
    assert all(c["exit_code"] == 0 and not c.get("timed_out", False) for c in commands[:32])
    last = commands[-1]
    assert last["label"] == "kernel-UnitaryEndpointExclusions"
    assert last["argv"][-3:] == ["--fresh", "-v", "UnitaryEndpointExclusions"]
    assert last["exit_code"] == -9 and last["timed_out"] is True and last["timeout_seconds"] == 1800
    assert last["timeout_cleanup"]["requested_signal"] == "SIGKILL"
    assert last["timeout_cleanup"]["signal_sent"] is True
    assert receipt["error"]["type"] == "TimeoutExpired"
    streams = {}
    for c in commands:
        for channel in ["stdout", "stderr"]:
            path = c["label"] + "." + channel
            data = z.read(path)
            assert digest(data) == c[channel + "_sha256"], path
            streams[path] = data.decode("utf-8")
    audit_stdout = z.read("fresh-type-and-axiom-audit.stdout")
    messages = [json.loads(line) for line in audit_stdout.decode().splitlines()]
    assert len(messages) == 16 and all(x["severity"] == "information" for x in messages)
    for name, message in zip(request["audits"], messages[:8], strict=True):
        data = message["data"]
        assert name + " :" in data and "Erdos1052.IsUnitaryPerfect n" in data
        assert "p ^ 2 ∣ n ↔ p = 53" in data
    axioms = {}
    for message in messages[8:]:
        found = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", message["data"])
        assert found
        name, values = found.groups()
        assert name not in axioms
        axioms[name] = sorted(v.strip() for v in values.split(",") if v.strip())
    assert axioms == receipt["axioms"]
    assert set(axioms) == set(request["audits"])
    assert all(set(values) <= {"propext", "Classical.choice", "Quot.sound"} for values in axioms.values())
    arch = receipt["object_archive"]
    packed = z.read(arch["path"])
    assert (len(packed), digest(packed)) == (arch["bytes"], arch["sha256"])
    t = tarfile.open(fileobj=io.BytesIO(packed), mode="r:gz")
    entries = t.getmembers()
    assert len(entries) == len(receipt["objects"]) == 62
    expected = {x["path"]: x for x in receipt["objects"]}
    assert len(expected) == 62 and {m.name for m in entries} == set(expected)
    native = []
    for entry in entries:
        assert entry.isfile() and not entry.name.startswith("/") and ".." not in pathlib.PurePosixPath(entry.name).parts
        obj = t.extractfile(entry).read()
        e = expected[entry.name]
        assert (len(obj), digest(obj)) == (e["bytes"], e["sha256"])
        native.append({"path": entry.name, "bytes": len(obj), "sha256": digest(obj)})
    version = z.read("lean-version.txt").decode().strip()
    assert receipt["lean_version"] == version
    assert "version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    report = {
        "schema": "e1052-qx4d-original-archive-authentication-v1",
        "session": "sess-20261214-0559-qx4d",
        "artifact_id": 16593351015, "run_id": 48915267162, "job_id": 150440574150,
        "source_commit": receipt["heads"]["evidence"],
        "archive_bytes": len(raw), "archive_sha256": digest(raw),
        "receipt_bytes": len(receipt_raw), "receipt_sha256": digest(receipt_raw),
        "all_archive_members": members, "authenticated_sources": source_rows,
        "authenticated_native_objects": native,
        "authenticated_command_streams": len(streams),
        "commands_identical_to_authenticated_job_log": True,
        "successful_prefix_commands": 32, "failed_command": last,
        "second_fresh_kernel_reached": False,
        "audit_stdout_bytes": len(audit_stdout), "audit_stdout_sha256": digest(audit_stdout),
        "exact_type_audits": 8, "standard_only_axiom_audits": 8,
        "original_result": "FAILED_TIMEOUT", "new_lean_execution": False,
        "official_stock_verdict": None,
    }
    return {"report": report, "raw_receipt": receipt_raw.decode(), "raw_streams": streams}

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--zip", required=True)
    p.add_argument("--request", required=True)
    p.add_argument("--commands", required=True)
    a = p.parse_args()
    print(json.dumps(verify(a.zip, a.request, a.commands), ensure_ascii=False))
