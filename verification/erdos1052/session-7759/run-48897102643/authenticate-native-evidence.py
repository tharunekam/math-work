#!/usr/bin/env python3
"""Authenticate original hosted evidence without running Lean or changing it."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
COMMIT = "b7ee425f46f3ff10c699c081183c3e87652aad0e"
ARCHIVE_SHA = "fd57c311471d77e430543f35ab2894a3f882c45c9ed5106ed29c99a5c79c71fd"
PREFIX = "verification/erdos1052/session-7759/"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ident(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def read_git(path):
    return subprocess.check_output(["git", "show", COMMIT + ":" + path], cwd=REPO)


def match(data, expected, label):
    require(ident(data) == expected, "identity mismatch: " + label)


def main():
    archive = HERE / "original-artifact.zip"
    original_archive = ident(archive.read_bytes())
    require(original_archive["sha256"] == ARCHIVE_SHA, "wrong original artifact archive")
    extracted = HERE / "extracted"
    members = {}
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), "duplicate ZIP names")
        for name in names:
            path = PurePosixPath(name)
            require(not path.is_absolute() and ".." not in path.parts, "unsafe ZIP member")
            require(not name.endswith("/"), "unexpected directory entry")
            data = z.read(name)
            require((extracted / name).read_bytes() == data, "extraction mismatch: " + name)
            members[name] = ident(data)
    present = {str(p.relative_to(extracted)) for p in extracted.rglob("*") if p.is_file()}
    require(present == set(members), "extracted member set differs from original archive")

    packet = extracted / "cross-seed-divisors-7759"
    receipt_path = packet / "receipt.json"
    original_receipt = ident(receipt_path.read_bytes())
    receipt = json.loads(receipt_path.read_text())
    manifest = json.loads((packet / "inputs.json").read_text())
    require(receipt["status"] == "passed", "native receipt did not pass")
    require(receipt["stock_verdict"] is None, "unexpected stock verdict")
    require(receipt["kernel_mode"] == "all_six_target_modules_over_genuine_imports", "wrong kernel mode")
    require(receipt["evidence_commit"] == COMMIT, "wrong source commit")
    bindings = {}
    for name, field in (("inputs.json", "manifest"),
                        ("check-cross-seed-divisors.py", "driver"),
                        ("Signatures7759.lean", "signatures")):
        archived = (packet / name).read_bytes()
        require(archived == read_git(PREFIX + name), "source-commit mismatch: " + name)
        match(archived, receipt[field], name)
        bindings[PREFIX + name] = ident(archived)
    require(bindings[PREFIX + "Signatures7759.lean"]["sha256"] == manifest["signature_sha256"],
            "signature manifest mismatch")
    workflow_path = ".github/workflows/swarm-cross-seed-divisors-7759.yml"
    workflow = read_git(workflow_path)
    workflow_text = workflow.decode()
    for expected in (manifest["canonical_commit"], manifest["formal_commit"],
                     manifest["mathlib_commit"], manifest["lean_commit"], manifest["lean_archive_sha256"]):
        require(expected in workflow_text, "workflow pin absent: " + expected)
    require("sha256sum -c -" in workflow_text, "workflow omits archive authentication")
    invocation = "run: python3 -I -u evidence/" + PREFIX + "check-cross-seed-divisors.py"
    require(invocation in workflow_text and "--fresh-imports" not in workflow_text and
            "--preflight-only" not in workflow_text, "wrong workflow verification mode")

    modules = [m["name"] for m in manifest["modules"]]
    require(len(modules) == len(set(modules)) == 6, "wrong module inventory")
    require(manifest["kernel_modules"] == modules, "incomplete or reordered kernel inventory")
    require(set(receipt["sources"]) == {m["path"] for m in manifest["modules"]}, "source receipt coverage")
    source_records = []
    for module in manifest["modules"]:
        data = (packet / (module["name"] + ".lean")).read_bytes()
        require(data == read_git(module["path"]), "source-commit mismatch: " + module["path"])
        match(data, receipt["sources"][module["path"]], module["path"])
        require(ident(data)["sha256"] == module["sha256"], "source-manifest mismatch")
        if "theorems" in module:
            actual = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", data.decode(), re.M)
            expected = [n.rsplit(".", 1)[-1] for n in module["theorems"]]
            require(sorted(actual) == sorted(expected), "source public theorem inventory")
        source_records.append(dict(module=module["name"], path=module["path"], **ident(data)))

    expected_objects = set(modules) | {"Signatures7759"}
    require(set(receipt["objects"]) == expected_objects, "object receipt coverage")
    actual_object_names = {p.stem for p in packet.glob("*.olean")}
    require(actual_object_names == expected_objects, "retained object coverage")
    objects = {}
    for name, expected in receipt["objects"].items():
        data = (packet / (name + ".olean")).read_bytes()
        match(data, expected, name + ".olean")
        objects[name] = ident(data)

    rows = receipt["commands"]
    expected_labels = ["git-canonical", "git-formal", "git-evidence", "lean-version", "git-mathlib",
                       "stage-canonical", "build-canonical", "lean-path"]
    expected_labels += ["compile-" + n for n in modules] + ["kernel-" + n for n in modules]
    expected_labels += ["compile-signatures", "kernel-signatures", "axioms"]
    require([r["label"] for r in rows] == expected_labels, "command coverage/order mismatch")
    require(len(rows) == 23, "wrong command count")
    commands = {r["label"]: r for r in rows}
    stage = receipt["LEAN_PATH"].split(":")[0]
    host_root = str(PurePosixPath(stage).parent)
    formal = host_root + "/formal"
    checker = host_root + "/checker"
    evidence = host_root + "/evidence"
    require(stage == host_root + "/stage-cross-seed-divisors-7759", "unexpected stage")
    previous_finish = datetime.fromisoformat(receipt["started_utc"])
    stream_records = {}
    for row in rows:
        require(row["exit_code"] == 0, "nonzero command: " + row["label"])
        require("timed_out_after_seconds" not in row, "timed out command")
        start = datetime.fromisoformat(row["started_utc"])
        finish = datetime.fromisoformat(row["finished_utc"])
        require(previous_finish <= start <= finish, "nonsequential command times")
        require(row["elapsed_seconds"] >= 0 and
                abs((finish - start).total_seconds() - row["elapsed_seconds"]) < 2,
                "inconsistent command duration")
        previous_finish = finish
        for stream in ("stdout", "stderr"):
            name = row[stream]
            require(name == row["label"] + "." + stream, "unexpected stream filename")
            data = (packet / name).read_bytes()
            match(data, row[stream + "_identity"], name)
            require(name not in stream_records, "duplicate raw stream")
            stream_records[name] = ident(data)
            if stream == "stderr":
                require(data == b"", "nonempty stderr: " + name)
    require(previous_finish <= datetime.fromisoformat(receipt["finished_utc"]), "receipt time precedes command completion")

    for label, directory, expected in (("git-canonical", checker, manifest["canonical_commit"]),
                                       ("git-formal", formal, manifest["formal_commit"]),
                                       ("git-evidence", evidence, COMMIT),
                                       ("git-mathlib", formal + "/.lake/packages/mathlib", manifest["mathlib_commit"])):
        row = commands[label]
        require(row["command"] == ["git", "rev-parse", "HEAD"] and row["cwd"] == directory, "wrong pin-query command")
        require((packet / row["stdout"]).read_text() == expected + "\n", "wrong pin-query result")
    for field in ("canonical_commit", "formal_commit", "mathlib_commit"):
        require(receipt[field] == manifest[field], "receipt/manifest pin mismatch")
    version = (packet / "lean-version.stdout").read_text()
    require(commands["lean-version"]["command"] == ["lean", "--version"], "wrong version command")
    require(commands["lean-version"]["cwd"] == formal, "wrong version cwd")
    require(version.strip() == receipt["lean_version"], "version receipt mismatch")
    expected_version = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit " + manifest["lean_commit"] + ", Release)\n"
    require(version == expected_version and (extracted / "lean-version.txt").read_text() == version, "wrong Lean version")
    require(manifest["lean_toolchain"] == "leanprover/lean4:v4.33.1", "wrong requested toolchain")

    require(commands["stage-canonical"]["command"] ==
            ["lean", "--run", checker + "/tools/oma_stage.lean", checker, manifest["canonical_module"], "--git"],
            "noncanonical staging command")
    require(commands["build-canonical"]["command"] == ["lake", "build", manifest["canonical_module"]], "wrong canonical build")
    require(commands["lean-path"]["command"] == ["lake", "env", "printenv", "LEAN_PATH"], "wrong path query")
    require(all(commands[n]["cwd"] == formal for n in ("stage-canonical", "build-canonical", "lean-path")), "wrong canonical cwd")
    raw_paths = (packet / "lean-path.stdout").read_text().strip().split(":")
    normalized = [posixpath.normpath(x if x.startswith("/") else formal + "/" + x) for x in raw_paths if x]
    require(receipt["LEAN_PATH"] == ":".join([stage] + normalized), "LEAN_PATH reconstruction mismatch")
    require(formal + "/.lake/packages/mathlib/.lake/build/lib/lean" in normalized and
            formal + "/.lake/build/lib/lean" in normalized, "genuine imports missing")
    strict = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true"]
    for name in modules + ["Signatures7759"]:
        suffix = "signatures" if name == "Signatures7759" else name
        compile_row, replay_row = commands["compile-" + suffix], commands["kernel-" + suffix]
        require(compile_row["command"] == strict + ["-o", name + ".olean", name + ".lean"], "wrong compiler command")
        require(replay_row["command"] == ["leanchecker", "-v", name], "wrong target-only checker command")
        require((packet / compile_row["stdout"]).read_bytes() == b"", "nonempty strict compiler stdout")
        require((packet / replay_row["stdout"]).read_text() == "replaying " + name + "\n", "wrong replay stdout")
        for row in (compile_row, replay_row):
            require(row["cwd"] == stage and row["LEAN_PATH"] == receipt["LEAN_PATH"], "native command environment mismatch")

    names = [n for m in manifest["modules"] for n in m.get("theorems", [])]
    require(len(names) == len(set(names)) == 5, "wrong axiom inventory")
    expected_audit = ("import Level18CrossSeedDivisors\n\n"
                      "/-! Exact named axiom audit for the cross-seed divisor application. -/\n\n"
                      + "".join("#print axioms " + n + "\n" for n in names))
    require((packet / "Audit7759.lean").read_text() == expected_audit, "wrong named audit source")
    require(commands["axioms"]["command"] == strict + ["Audit7759.lean"], "wrong audit command")
    require(commands["axioms"]["cwd"] == stage and commands["axioms"]["LEAN_PATH"] == receipt["LEAN_PATH"], "wrong audit environment")
    actual_axioms = {}
    for line in (packet / "axioms.stdout").read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        require(m is not None and m[1] not in actual_axioms, "invalid or duplicate axiom report")
        deps = m[2].split(", ") if m[2] else []
        require(set(deps) <= ALLOWED, "nonstandard axiom")
        actual_axioms[m[1]] = deps
    require(set(actual_axioms) == set(names) and actual_axioms == receipt["axioms"], "axiom receipt/inventory mismatch")

    canonical = {}
    actual_canonical = {str(p.relative_to(packet / "canonical-source")) for p in (packet / "canonical-source").rglob("*.lean")}
    require(actual_canonical == set(receipt["canonical_sources"]), "canonical source coverage")
    for name, expected in receipt["canonical_sources"].items():
        data = (packet / "canonical-source" / name).read_bytes()
        match(data, expected, name)
        canonical[name] = ident(data)
    require(len(canonical) == 9 and manifest["canonical_module"].replace(".", "/") + ".lean" in canonical,
            "wrong canonical source set")
    original_lake = (packet / "lakefile.original.toml").read_text()
    appended = ""
    for lib in ("OMAStatements", "OMAReductions"):
        appended += '\n[[lean_lib]]\nname = "' + lib + '"\nglobs = ["' + lib + '.+"]\n'
        appended += 'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
    require((packet / "lakefile.staged.toml").read_text() == original_lake + appended, "unexpected lakefile modification")
    canonical_log = (packet / "build-canonical.stdout").read_text()
    require("Build completed successfully (8996 jobs)." in canonical_log, "canonical build completion missing")
    require("declaration uses 'sorry'" not in canonical_log, "canonical sorry warning")
    require("Decompressed 8690 file(s)" in (extracted / "cache.log").read_text(), "cache completion missing")

    # Check original bytes again after authentication; outputs are outside them.
    require(ident(archive.read_bytes()) == original_archive and ident(receipt_path.read_bytes()) == original_receipt,
            "original archive or receipt changed")
    for name, expected in members.items():
        match((extracted / name).read_bytes(), expected, "final original member " + name)
    result = {
        "session": manifest["session"], "reviewer": "/root/audit_swarm",
        "reviewed_utc": datetime.now(timezone.utc).isoformat(),
        "status": "AUTHENTICATED_TARGETED_NATIVE_EVIDENCE_ACCEPTED",
        "native_evidence_verdict": "accepted",
        "native_verdict": "strict_compilation_and_all_six_target_module_replays_plus_signatures_passed",
        "stock_verdict": None,
        "scope": "Exact 23-case cross-seed odd-cofactor application; finite research support, not a registered-root solution",
        "run_id": 48897102643, "artifact_id": 16583120191, "source_commit": COMMIT,
        "original_archive": original_archive, "original_receipt": original_receipt,
        "authenticator": ident(Path(__file__).read_bytes()), "workflow_at_source_commit": ident(workflow),
        "counts": {"original_archive_members": len(members), "manifest_module_sources": len(modules),
                   "signature_sources": 1, "generated_audit_sources": 1, "canonical_sources": len(canonical),
                   "all_retained_lean_sources": len(modules) + 2 + len(canonical),
                   "actual_olean_objects": len(objects), "commands": len(rows), "raw_streams": len(stream_records),
                   "strict_module_compiles_including_signatures": 7, "target_module_replays": 6,
                   "signature_replays": 1, "named_axiom_reports": len(actual_axioms)},
        "source_commit_bindings": bindings, "module_sources": source_records, "actual_objects": objects,
        "canonical_sources": canonical, "command_labels": expected_labels, "raw_streams": stream_records,
        "all_commands_exit_zero": True, "all_stderr_empty": True, "all_seven_strict_compile_stdout_empty": True,
        "all_seven_exact_replay_messages": True, "named_axioms": actual_axioms,
        "allowed_axioms": sorted(ALLOWED), "lean_version": receipt["lean_version"],
        "pins": {k: manifest[k] for k in ("canonical_commit", "formal_commit", "mathlib_commit", "lean_commit", "lean_toolchain", "lean_archive_sha256")},
        "kernel_mode": receipt["kernel_mode"], "LEAN_PATH": receipt["LEAN_PATH"],
        "archive_members": members, "original_files_preserved": True,
        "lean_or_kernel_reexecuted_by_this_review": False,
        "issues": [],
        "observations": [
            "The retained canonical build has 1189 pre-existing linter warning lines and no declaration-uses-sorry warning; its exit is zero. The seven strict custom/signature compiles have empty stdout and stderr.",
            "All five named transitive axiom reports use only approved standard axioms.",
            "The archive authenticates the recorded hosted execution. This offline review does not reexecute Lean.",
            "The canonical stager/catalog identities and compiler release-archive check are bound by the pinned workflow and original receipt; the release archive and those two canonical control files are not included in this uploaded artifact.",
            "The prior all-import replay run 48893323491 is separate and is neither required for nor incorporated into this target-module verdict."
        ],
    }
    output = HERE / "authenticated-native-review.json"
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "stock_verdict": None,
                      "counts": result["counts"], "review": ident(output.read_bytes()),
                      "original_receipt": original_receipt}, indent=2))


if __name__ == "__main__":
    main()
