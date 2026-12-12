#!/usr/bin/env python3
"""Independently authenticate an already completed conditional GPath support adapter run's original ZIP.

This reader never executes Lean or modifies the proof checkout. A PASS requires
all exact source/type/compiler/kernel/axiom gates. It does not grant OMA stock
acceptance or remove any hypotheses from the frozen theorem statement.
"""
import argparse
import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import zipfile


HP = "verification/erdos128/session-82f0/gpath-support/harness/"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.")


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def require_binding(raw, expected):
    actual = binding(raw)
    assert all(actual[k] == expected[k] for k in actual), (actual, expected)
    return actual


def safe(path):
    p = PurePosixPath(path)
    assert not p.is_absolute() and ".." not in p.parts and ":" not in path
    return path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--directory", required=True, type=Path)
    parser.add_argument("--run", required=True, type=int)
    parser.add_argument("--job", required=True, type=int)
    parser.add_argument("--artifact", required=True, type=int)
    parser.add_argument("--activation", required=True)
    parser.add_argument("--source", required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    root = args.directory
    artifact = next(x for x in json.loads((root / "github-artifacts.json").read_bytes())["artifacts"]
                    if x["id"] == args.artifact)
    job = next(x for x in json.loads((root / "github-jobs.json").read_bytes())["jobs"]
               if x["id"] == args.job)
    assert job["run_id"] == args.run and job["status"] == "completed" and job["conclusion"] == "success"
    assert artifact["workflow_run"]["id"] == args.run
    assert artifact["workflow_run"]["head_sha"] == args.activation
    archive = root / "original-artifact.zip"
    assert archive.stat().st_size == artifact["size_in_bytes"]
    with archive.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    assert "sha256:" + digest == artifact["digest"]

    def git_show(commit, path):
        return subprocess.check_output(["git", "show", commit + ":" + safe(path)], cwd=args.repository)

    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        assert len(names) == len(set(names))
        members = {}
        for item in z.infolist():
            safe(item.filename)
            if item.is_dir():
                continue
            sha = hashlib.sha256()
            blob = hashlib.sha1(b"blob " + str(item.file_size).encode() + b"\0")
            length = 0
            with z.open(item) as f:
                while chunk := f.read(1024 * 1024):
                    sha.update(chunk)
                    blob.update(chunk)
                    length += len(chunk)
            assert length == item.file_size
            members[item.filename] = {"bytes": length, "sha256": sha.hexdigest(), "git_blob": blob.hexdigest()}

        indexes = {}
        for prefix in ("e128-gpath-environment", "e128-gpath-verification"):
            index_name = prefix + "/SHA256SUMS"
            indexed = set()
            for line in z.read(index_name).decode().splitlines():
                sha, rel = line.split("  ", 1)
                name = prefix + "/" + safe(rel)
                assert name not in indexed and members[name]["sha256"] == sha
                indexed.add(name)
            assert indexed == {n for n in members if n.startswith(prefix + "/") and n != index_name}
            indexes[index_name] = len(indexed)

        control_bindings = {}
        for rel in ("active.json", "pins.json", "run.py", "prepare.py", "common.py"):
            path = HP + rel
            raw = z.read("control/" + path)
            assert raw == git_show(args.activation, path)
            control_bindings[rel] = binding(raw)
        active = json.loads(z.read("control/" + HP + "active.json"))
        assert active["source_commit"] == args.source and active["request_sha256"] == args.request_sha256
        request_bytes = z.read("e128-gpath-verification/request.json")
        assert binding(request_bytes)["sha256"] == args.request_sha256
        assert request_bytes == z.read("control/" + safe(active["request"]))
        assert request_bytes == git_show(args.activation, active["request"])
        request = json.loads(request_bytes)
        assert request["schema_version"] == 1 and request["kind"] == "E128_GPATH_SUPPORT"
        assert request["source_commit"] == args.source and request["support_scope"] == active["support_scope"]
        assert request["support_scope"] == "bind-gpath11-to-original-heavy-supports"
        assert [m["module"] for m in request["modules"]] == ["Interpolation", "W160Mask", "SupportLift", "E128Session82f0.GPathSupport.Defs", "E128Session82f0.GPathSupport.Maps", "E128Session82f0.GPathSupport.Bridge"]
        assert request["compile_timeout_seconds"] == request["kernel_timeout_seconds"] == 1800
        assert len(request["theorems"]) == 9
        assert request["contract"]["sha256"] == "7daf359f47f596a28e26fd6418489be55824f8d37fd36972be93b9af0b78553f"
        tree = subprocess.check_output(["git", "rev-parse", args.source + "^{tree}"], cwd=args.repository).decode().strip()
        assert request["source_tree"] == tree
        pins_bytes = z.read("control/" + HP + "pins.json")
        pins = json.loads(pins_bytes)
        assert set(pins["allowed_axioms"]) == STANDARD_AXIOMS
        assert request["pins"] == binding(pins_bytes)
        runtime_bytes = z.read("e128-gpath-verification/runtime.json")
        runtime = json.loads(runtime_bytes)
        assert runtime_bytes == z.read("e128-gpath-environment/runtime.json")
        assert runtime["pins"] == request["pins"] and runtime["status"] == "prepared"
        assert runtime["package_revisions"] == pins["packages"]
        assert runtime["mathlib_root_object"]["bytes"] > 0
        environment = json.loads(z.read("e128-gpath-environment/result.json"))
        assert environment["status"] == "prepared" and environment["pins"] == request["pins"]
        assert environment["lean_release_archive"]["sha256"] == pins["lean_release_sha256"]
        verdict_bytes = z.read("e128-gpath-verification/verdict.json")
        verdict = json.loads(verdict_bytes)
        assert verdict["status"] == "passed" and verdict["registered_stock_verdict"] is None
        assert verdict["github_run"] == str(args.run)
        assert verdict["host_commit"] == verdict["github_sha"] == args.activation
        assert verdict["source_commit"] == args.source and verdict["support_scope"] == request["support_scope"]
        require_binding(request_bytes, verdict["request"])
        require_binding(runtime_bytes, verdict["runtime"])

        commands_by_prefix = {}
        for prefix in ("e128-gpath-environment", "e128-gpath-verification"):
            commands = json.loads(z.read(prefix + "/commands.json"))
            commands_by_prefix[prefix] = commands
            for c in commands:
                assert c["exit_code"] == 0 and not c.get("timed_out") and not c.get("launch_error"), c
                for stream in ("stdout", "stderr"):
                    require_binding(z.read(prefix + "/" + safe(c[stream]["path"])), c[stream])

        commands = commands_by_prefix["e128-gpath-verification"]
        env_commands = commands_by_prefix["e128-gpath-environment"]

        def output(prefix, c, stream="stdout"):
            return z.read(prefix + "/" + c[stream]["path"])

        by_label = {c["label"]: c for c in commands}
        assert len(by_label) == len(commands)
        for command in commands:
            if command["label"].startswith(("compile-", "kernel-")) or command["label"] == "named-axioms":
                assert command["cwd"] == "/home/runner/work/math-work/math-work/e128-gpath-verification/objects"
                assert command["timeout_seconds"] == 1800
        for label, expected in (("host-commit", args.activation), ("source-commit", args.source)):
            assert output("e128-gpath-verification", by_label[label]).decode().strip() == expected
        version = output("e128-gpath-verification", by_label["compiler-version"]).decode()
        assert pins["compiler_commit"] in version and "4.33.1" in version
        env_labels = {c["label"]: c for c in env_commands}
        assert output("e128-gpath-environment", env_labels["formal-commit"]).decode().strip() == pins["formal_commit"]
        for package, sha in pins["packages"].items():
            assert output("e128-gpath-environment", env_labels["package-" + package]).decode().strip() == sha

        source_entries = request["modules"] + request.get("data", [])
        assert len(verdict["sources"]) == len(source_entries)
        for i, (entry, actual) in enumerate(zip(source_entries, verdict["sources"])):
            assert actual["path"] == entry["path"]
            raw = z.read("e128-gpath-verification/" + safe(actual["snapshot"]))
            require_binding(raw, actual)
            require_binding(raw, entry)
            assert raw == git_show(args.source, entry["path"])
            assert raw == output("e128-gpath-verification", by_label[f"source-{i:03d}"])

        contract = request["contract"]
        assert contract["module"] == "E128Expected82f0"
        contract_name = "e128-gpath-verification/objects/" + contract["module"].replace(".", "/") + ".lean"
        assert z.read(contract_name) == contract["content"].encode()
        require_binding(z.read(contract_name), contract)
        require_binding(z.read(contract_name), verdict["contract"])
        module_names = [m["module"] for m in request["modules"]] + [contract["module"]]
        assert len(module_names) == len(set(module_names))
        expected_stages = [(kind, name) for name in module_names for kind in ("strict_compile", "fresh_kernel")]
        assert [(s["kind"], s["module"]) for s in verdict["stages"]] == expected_stages
        assert [x["module"] for x in verdict["objects"]] == module_names
        for stage in verdict["stages"]:
            c = commands[stage["command_index"]]
            name = stage["module"]
            stem = name.replace(".", "/")
            if stage["kind"] == "strict_compile":
                expected = [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", stem + ".olean", stem + ".lean"]
                assert c["label"] == "compile-" + name
                assert not FORBIDDEN.search(output("e128-gpath-verification", c) + output("e128-gpath-verification", c, "stderr"))
            else:
                expected = [runtime["checker"], "--verbose", name]
                assert c["label"] == "kernel-" + name
            assert c["command"] == expected and stage["exit"] == c["exit_code"] == 0
        for obj in verdict["objects"]:
            actual = members["e128-gpath-verification/objects/" + obj["module"].replace(".", "/") + ".olean"]
            assert all(actual[k] == obj[k] for k in actual)

        targets = request["theorems"] + ["E128Expected82f0.exact_type"]
        assert len(targets) == len(set(targets))
        audit = "".join("import " + name + "\n" for name in module_names)
        audit += "\n".join("#print axioms " + name for name in targets) + "\n"
        audit_name = "e128-gpath-verification/objects/E128AxiomAudit82f0.lean"
        assert z.read(audit_name) == audit.encode()
        require_binding(z.read(audit_name), verdict["audit_source"])
        c = by_label["named-axioms"]
        assert c["command"] == [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", "E128AxiomAudit82f0.lean"]
        raw_output = output("e128-gpath-verification", c)
        assert not FORBIDDEN.search(raw_output + output("e128-gpath-verification", c, "stderr"))
        text = raw_output.decode()
        parsed = {}
        for name in targets:
            m = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
            if m:
                actual = {s.strip() for s in m.group(1).split(",") if s.strip()}
            else:
                assert re.search("'" + re.escape(name) + "' does not depend on any axioms", text), name
                actual = set()
            assert actual <= STANDARD_AXIOMS
            parsed[name] = sorted(actual)
        assert parsed == verdict["named_axioms"]

        raw_names = {n for n in members if n.split("/")[0] in ("e128-gpath-environment", "e128-gpath-verification")
                     and len(PurePosixPath(n).parts) == 2}
        raw_names.update((contract_name, audit_name))
        raw_names.update("control/" + HP + n for n in control_bindings)
        for name in sorted(raw_names):
            dest = root / "raw" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(z.read(name))
            assert binding(dest.read_bytes()) == members[name]

        receipt = {
            "status": "AUTHENTICATED_CONDITIONAL_GPATH_SUPPORT_PASS",
            "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "run_id": args.run, "job_id": args.job, "artifact_id": args.artifact,
            "run_url": f"https://github.com/tharunekam/math-work/actions/runs/{args.run}",
            "activation_head": args.activation, "source_commit": args.source,
            "request_sha256": args.request_sha256, "support_scope": request["support_scope"],
            "scope": request["scope"], "registered_stock_verdict": None,
            "artifact_bytes": archive.stat().st_size, "artifact_sha256": digest,
            "strict_compile_modules": len(module_names), "fresh_kernel_modules": len(module_names),
            "named_axioms": parsed, "all_staged_source_bindings_verified": True,
            "independent_contract": contract, "control_bindings": control_bindings,
            "verdict": binding(verdict_bytes), "authenticated_indexes": indexes,
            "raw_files_preserved": len(raw_names),
            "raw_bytes_preserved": sum(members[n]["bytes"] for n in raw_names),
            "authenticator": binding(Path(__file__).read_bytes()), "members": members,
        }
        (root / "authenticated-receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        print(json.dumps({k: v for k, v in receipt.items() if k not in ("members", "independent_contract")}, indent=2))


if __name__ == "__main__":
    main()
