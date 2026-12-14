#!/usr/bin/env python3
"""Authenticate the original completed D0 repair receipt without rerunning Lean."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

HERE = Path(__file__).resolve().parent
OUT = HERE / "accepted"
SOURCE = "82ee4dd79dd9b975a77d3535cf94cefa644aeacd"
CONTROL = "3445b5d155561f30ff733a8355f42d557f4283dc"
REQUEST_SHA = "057bc64bb7ff3629509259b4700569b336273beb7fff6c8d5fe3ded3eeb05761"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def require(raw, expected):
    got = binding(raw)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            assert got[key] == expected[key], (key, got, expected)
    return got


def safe(name):
    assert name and not any(c in name for c in ("\\", "\0", "\n", "\r"))
    assert not PurePosixPath(name).is_absolute()
    assert all(p not in ("", ".", "..") for p in name.split("/"))
    return name


def main():
    meta = json.loads((OUT / "artifact-metadata.json").read_bytes())
    artifact, run = meta["artifact"], meta["run"]
    assert run["id"] == 49254932849 and run["run_attempt"] == 1
    assert run["head_sha"] == CONTROL and run["status"] == "completed"
    assert run["conclusion"] == "success"
    assert run["path"] == ".github/workflows/erdos128-d0-domain-repair-session-46fb.yml"
    assert artifact["id"] == 16735732155 and not artifact["expired"]
    assert artifact["workflow_run"]["id"] == run["id"]
    assert artifact["workflow_run"]["head_sha"] == CONTROL
    assert artifact["name"] == "e128-d0-domain-repair-46fb-49254932849-1"
    raw = (OUT / "artifact.zip").read_bytes()
    assert len(raw) == artifact["size_in_bytes"] == 3497614
    assert "sha256:" + hashlib.sha256(raw).hexdigest() == artifact["digest"]
    assert hashlib.sha256(raw).hexdigest() == "2986894d3f1c66509464832eb098293c7f15981785dcb7443e90b4965f7217de"
    files = {}
    with zipfile.ZipFile(OUT / "artifact.zip") as z:
        assert len(z.infolist()) == 292
        for item in z.infolist():
            assert not item.is_dir() and not item.flag_bits & 1
            name = safe(item.filename)
            assert name not in files
            assert stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG)
            files[name] = z.read(item)
            assert len(files[name]) == item.file_size
    for name in files:
        parts = name.split("/")
        assert all("/".join(parts[:i]) not in files for i in range(1, len(parts)))

    def read(name):
        return files[safe(name)]

    def obj(name):
        return json.loads(read(name))

    indexes = []
    for name in sorted(files):
        if not name.endswith("/SHA256SUMS") or not name.startswith("domain-"):
            continue
        parent = str(PurePosixPath(name).parent)
        entries = []
        for line in read(name).decode().splitlines():
            sha, rel = line.split("  ", 1)
            full = parent + "/" + safe(rel)
            assert hashlib.sha256(read(full)).hexdigest() == sha
            entries.append(full)
        assert len(entries) == len(set(entries))
        # The pinned Recorder.index excludes every nested SHA256SUMS name.
        # Each excluded nested index is independently checked in this loop.
        actual = sorted(x for x in files if x.startswith(parent + "/")
                        and PurePosixPath(x).name != "SHA256SUMS")
        assert sorted(entries) == actual, name
        indexes.append({"path": name, "entries": len(entries)})

    request_raw = (HERE / "request.json").read_bytes()
    assert hashlib.sha256(request_raw).hexdigest() == REQUEST_SHA
    request = json.loads(request_raw)
    assert read("domain-proof/request.json") == request_raw
    assert read("domain-preflight/request.json") == request_raw
    assert request["source_commit"] == SOURCE
    for entry in request["source_files"]:
        for prefix in ("domain-proof", "domain-preflight"):
            data = read(prefix + "/source-snapshot/" + entry["path"])
            require(data, entry)
    for entry in request["control_files"]:
        for prefix in ("domain-proof", "domain-preflight"):
            require(read(prefix + "/control-snapshot/" + entry["path"]), entry)

    verdict = obj("domain-proof/verdict.json")
    generic = obj("domain-proof/generic/verdict.json")
    domain = obj("domain-proof/domain/verdict.json")
    runtime = obj("domain-environment/runtime.json")
    assert verdict["status"] == generic["status"] == domain["status"] == "passed"
    assert verdict["source_commit"] == generic["base_commit"] == domain["source_revision"] == SOURCE
    assert verdict["control_commit"] == CONTROL
    assert str(verdict["github_run"]) == "49254932849" and str(verdict["github_run_attempt"]) == "1"
    assert verdict["concrete_tree_checked"] is False
    assert verdict["full_d0_donor_verdict"] is None and verdict["registered_stock_verdict"] is None
    require(read("domain-proof/generic/verdict.json"), verdict["generic_receipt"])
    require(read("domain-proof/domain/verdict.json"), verdict["domain_receipt"])
    require(read("domain-proof/generic/verdict.json"), domain["generic_receipt"])
    assert runtime["status"] == "prepared" and runtime["pins"] == request["pins"]
    assert read("domain-proof/prepared-runtime.json") == read("domain-environment/runtime.json")
    assert generic["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert generic["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert generic["package_revisions"] == runtime["package_revisions"]
    for key, binary in (("compiler", "lean"), ("kernel_checker", "leanchecker")):
        assert generic[key] == domain[key] == runtime["binaries"][binary]
    assert generic["compiler_version"] == domain["compiler_version"]
    assert "4.33.1" in generic["compiler_version"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in generic["compiler_version"]

    command_sets = {}
    command_count = 0
    for name in sorted(files):
        if not name.endswith("/commands.json") or not name.startswith("domain-"):
            continue
        rows = obj(name)
        assert isinstance(rows, list)
        parent = str(PurePosixPath(name).parent)
        for row in rows:
            assert row["exit_code"] == 0 and not row.get("timed_out") and not row.get("launch_error")
            for stream in ("stdout", "stderr"):
                require(read(parent + "/" + safe(row[stream]["path"])), row[stream])
        command_sets[name] = rows
        command_count += len(rows)

    def outputs(parent, row):
        return tuple(read(parent + "/" + row[k]["path"]) for k in ("stdout", "stderr"))

    pairs = []
    generic_commands = command_sets["domain-proof/generic/commands.json"]
    for item in generic["objects"]:
        name = item["module"]
        compiles = [r for r in generic_commands if r["label"] == "compile-" + name]
        kernels = [r for r in generic_commands if r["label"] == "kernel-" + name]
        assert len(compiles) == len(kernels) == 1
        c, k = compiles[0], kernels[0]
        assert all(x in c["command"] for x in ("-j1", "-DElab.async=false", "-DwarningAsError=true", "-o"))
        assert k["command"][-2:] == ["--verbose", name]
        assert outputs("domain-proof/generic", c) == (b"", b"")
        ko, ke = outputs("domain-proof/generic", k)
        assert not ke and not re.search(rb"\b(?:error|warning):|sorryAx", ko)
        require(read("domain-proof/generic/objects/" + name.replace(".", "/") + ".olean"), item)
        pairs.append({"module": name, "compile_seconds": c["seconds"], "kernel_seconds": k["seconds"]})
    assert len(generic["stages"]) == 14 and len(pairs) == 7
    expected_modules = {x["module"] for x in request["numeric_manifest"]["modules"]}
    assert set(domain["modules"]) == expected_modules == set(verdict["checked_modules"])
    for name, item in domain["modules"].items():
        assert item["status"] == "passed"
        parent = "domain-proof/domain/modules/" + name
        rows = command_sets[parent + "/commands.json"]
        assert [x["label"] for x in rows] == ["strict-compile", "fresh-kernel"]
        c, k = rows
        assert all(x in c["command"] for x in ("-j1", "-DElab.async=false", "-DwarningAsError=true", "-o"))
        assert k["command"][-2:] == ["--verbose", name]
        assert outputs(parent, c) == (b"", b"")
        ko, ke = outputs(parent, k)
        assert not ke and not re.search(rb"\b(?:error|warning):|sorryAx", ko)
        objpath = "domain-proof/domain/objects/" + name.replace(".", "/")
        require(read(objpath + ".olean"), item["object"])
        require(read(objpath + ".lean"), item["source"])
        pairs.append({"module": name, "compile_seconds": c["seconds"], "kernel_seconds": k["seconds"]})
    assert len(pairs) == 14
    for prefix, data in (("domain-proof/generic", generic), ("domain-proof/domain", domain)):
        for item in data["sources"]:
            require(read("domain-proof/source-snapshot/" + item["path"]), item) if item["path"] in {x["path"] for x in request["source_files"]} else require(read("domain-proof/control-snapshot/expected.lean"), item)
    assert domain["named_axioms"] == verdict["named_axioms"]
    assert set(domain["named_axioms"]) == set(request["numeric_manifest"]["audit_names"])
    audits = {}
    for parent, data in (("domain-proof/generic", generic), ("domain-proof/domain", domain)):
        row = [x for x in command_sets[parent + "/commands.json"] if x["label"] == "named-axioms"]
        assert len(row) == 1
        stdout, stderr = outputs(parent, row[0])
        assert not stderr and not re.search(rb"\b(?:error|warning):|sorryAx", stdout)
        text = stdout.decode()
        for name, claimed in data["named_axioms"].items():
            match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
            if match:
                actual = {x.strip() for x in match.group(1).split(",") if x.strip()}
            else:
                assert "'" + name + "' does not depend on any axioms" in text
                actual = set()
            assert actual == set(claimed) and actual <= ALLOWED and name not in audits
            audits[name] = sorted(actual)
    assert len(audits) == 27
    report = {"session_id": "sess-20261214-0605-46fb", "status": "CONDITIONAL_DOMAIN_GATE_AUTHENTICATED",
        "source_commit": SOURCE, "control_commit": CONTROL, "run_id": run["id"], "run_attempt": 1,
        "job_id": 151534052199, "artifact": artifact, "archive_binding": binding(raw),
        "zip_members": len(files), "indexed_trees": indexes, "command_count": command_count,
        "strict_compile_kernel_pairs": pairs, "named_axioms": audits,
        "compiler_version": generic["compiler_version"], "formal_commit": generic["formal_commit"],
        "mathlib_commit": generic["mathlib_commit"], "source_files_bound": len(request["source_files"]),
        "all_compile_stdout_empty": True, "all_compile_and_kernel_stderr_empty": True,
        "full_d0_donor_proved": False, "concrete_tree_checked": False,
        "canonical_original_module_integration_pending": True, "registered_stock_verdict": None,
        "authenticator": binding(Path(__file__).read_bytes())}
    (OUT / "receipt-authentication.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "pairs": len(pairs), "audits": len(audits),
                      "commands": command_count, "members": len(files),
                      "receipt": binding((OUT / "receipt-authentication.json").read_bytes())}))


if __name__ == "__main__":
    main()
