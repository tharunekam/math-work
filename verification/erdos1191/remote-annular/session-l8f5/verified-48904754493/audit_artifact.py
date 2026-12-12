"""Read-only authentication of the first exact E1191 hosted research receipt.

Inputs are the ZIP plus separately retrieved GitHub run and artifact metadata.
No Lean execution is performed or simulated by this receipt audit.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import zipfile

RUN = 48904754493
ATTEMPT = 1
HEAD = "1479ff5ffb8741354e51a9968bccec5f3e0b8f78"
WORKFLOW_PATH = ".github/workflows/e1191-remote-annular-l8f5.yml"
DRIVER_SHA = "fdeea4d3d15b17b3895a2b5e267776dff3955ef62b64fd7c12a8a9471c3afbeb"
REQUEST_SHA = "3a224f1543171a734e1a64e0e6784321ee6945db187d8b5089a82e132e50995c"
WORKFLOW_SHA = "dd7d72bb38c13790b4873f43bbb16e85e508e36d5a1c0180efd9605986c6c984"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true", "--json"]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def audit(archive, run, artifact):
    zip_sha = hashlib.file_digest(archive.open("rb"), "sha256").hexdigest()
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HEAD,
         "GitHub run/attempt/head binding")
    need(run["name"] == "E1191 remote annular statistic l8f5" and run["path"] == WORKFLOW_PATH
         and run["event"] == "push" and run["head_branch"] == "swarm/problem-Erdos1191.erdos_1191.parts.i",
         "GitHub workflow/branch binding")
    need(run["status"] == "completed" and run["conclusion"] in {"success", "failure"}, "unfinished or unsupported run outcome")
    need(artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD,
         "artifact workflow provenance")
    need(artifact["name"] == f"e1191-remote-annular-l8f5-{RUN}-{ATTEMPT}" and artifact["expired"] is False,
         "artifact name/availability")
    need(artifact["digest"] == "sha256:" + zip_sha, "ZIP differs from independent GitHub artifact digest")
    need(artifact["size_in_bytes"] == archive.stat().st_size, "artifact ZIP byte count")
    with zipfile.ZipFile(archive) as z:
        members = z.infolist()
        need(len({x.filename for x in members}) == len(members), "duplicate ZIP entries")
        files = {x.filename for x in members if not x.is_dir()}
        need(all(not PurePosixPath(x).is_absolute() and ".." not in PurePosixPath(x).parts for x in files), "unsafe ZIP path")
        manifests = [x for x in files if x.endswith("artifact-manifest.json")]
        need(len(manifests) == 1, "missing or ambiguous artifact manifest")
        prefix = manifests[0][:-len("artifact-manifest.json")]
        need(all(x.startswith(prefix) for x in files), "files outside artifact root")
        names = {x[len(prefix):] for x in files}

        def read(name):
            need(name in names, "missing artifact member: " + name)
            return z.read(prefix + name)

        def obj(name):
            return json.loads(read(name))

        manifest = obj("artifact-manifest.json")["files"]
        need(len({x["path"] for x in manifest}) == len(manifest), "duplicate manifest paths")
        need({x["path"] for x in manifest} == names - {"artifact-manifest.json"}, "manifest coverage")
        for row in manifest:
            data = read(row["path"])
            need(len(data) == row["bytes"] and digest(data) == row["sha256"], "manifest mismatch: " + row["path"])
        base = {"provenance_bound": True, "run_id": RUN, "run_attempt": ATTEMPT, "head_sha": HEAD,
                "artifact_id": artifact["id"], "archive_sha256": zip_sha, "archive_bytes": archive.stat().st_size,
                "member_count": len(names), "official_checked": False, "stock_verdict": None,
                "registered_H2_proved": False, "root_proved": False, "complete": False,
                "verified_modules": [], "failure": None,
                "evidence_scope": {
                    "native_commands": "Actual hosted compiler and independent kernel receipts; not rerun by this auditor.",
                    "local_imports": "Object and sidecar payloads independently rehashed from the authenticated ZIP.",
                    "external_imports": "Measured by the authenticated hosted driver; external cache payloads are not in this ZIP and are not rehashed locally."
                }}
        if "source-authentication.json" not in names:
            need(run["conclusion"] == "failure" and "failure.json" in names, "missing source authentication")
            base.update(status="AUTHENTICATED_EARLY_FAILURE", failure=obj("failure.json"))
            return base
        for file, expected in [("check.py", DRIVER_SHA), ("request.json", REQUEST_SHA), ("workflow.yml", WORKFLOW_SHA)]:
            need(digest(read(file)) == expected, "frozen launch bytes: " + file)
        r = obj("request.json")
        binding = obj("source-authentication.json")
        need(binding["driver_commit"] == HEAD and binding["github_run_id"] == str(RUN)
             and binding["github_run_attempt"] == str(ATTEMPT), "source receipt run binding")
        need(binding["driver_sha256"] == DRIVER_SHA and binding["request_sha256"] == REQUEST_SHA
             and binding["workflow_sha256"] == WORKFLOW_SHA and binding["workflow_path"] == WORKFLOW_PATH,
             "source receipt driver binding")
        need(binding["session"] == r["session"] and binding["baseline_commit"] == r["baseline_commit"]
             and binding["w96_commit"] == r["w96_commit"], "source receipt original pins")
        need(binding["audit_names"] == r["audit_names"] and binding["original_archives_modified"] is False,
             "source audit scope")
        for key, file in [("w96_source", "originals/W96Candidate.lean"), ("w96_generator", "originals/prepare_weight_input.py")]:
            row, data = r[key], read(file)
            need(binding[key] == row and digest(data) == row["sha256"] and git_blob(data) == row["git_blob"]
                 and len(data) == row["bytes"], "original W96 input bytes: " + key)
        module_rows = {row["module"]: row for row in r["modules"]}
        need(len(module_rows) == 11, "eleven original module identities")
        lean_members = {x for x in names if x.startswith("build/") and x.endswith(".lean")}
        need(lean_members == {"build/" + m.replace(".", "/") + ".lean" for m in module_rows}, "build source inventory")
        expected_binding_rows = []
        for row in r["modules"]:
            path = "build/" + row["module"].replace(".", "/") + ".lean"
            data = read(path)
            need(digest(data) == row["sha256"] and len(data) == row["bytes"], "module source: " + row["module"])
            if row["checkout"] != "generated":
                need(git_blob(data) == row["git_blob"], "module Git blob: " + row["module"])
            expected_binding_rows.append({**row, "staged_path": path})
        need(binding["modules"] == expected_binding_rows, "complete source authentication rows")
        commands = obj("commands.json")
        need(len({x["label"] for x in commands}) == len(commands), "duplicate command labels")
        command_map = {x["label"]: x for x in commands}
        for record in commands:
            label = record["label"]
            for kind in ("stdout", "stderr"):
                path = "raw/" + label + "." + kind
                need(record[kind] == path and record[kind + "_sha256"] == digest(read(path)), "raw command stream: " + path)
            need(record["resources_sha256"] == digest(read("raw/" + label + ".resources")), "raw resources: " + label)
            executed = record["executed_argv"]
            need(executed[:3] == ["/usr/bin/time", "-v", "-o"] and executed[4:7] ==
                 ["timeout", "--kill-after=30s", str(record["timeout_seconds"]) + "s"]
                 and executed[7:] == record["argv"], "recorded execution wrapper: " + label)
        if "summary.json" not in names:
            need(run["conclusion"] == "failure" and "failure.json" in names, "missing proof summary")
            base.update(status="AUTHENTICATED_SETUP_FAILURE", failure=obj("failure.json"), command_count=len(commands))
            return base
        runtime, summary = obj("runtime.json"), obj("summary.json")
        need(runtime["formal_commit"] == r["formal_commit"] and runtime["mathlib_commit"] == r["mathlib_commit"]
             and runtime["package_revisions"] == r["package_revisions"], "runtime source/package pins")
        need("version 4.33.1," in runtime["version"] and r["lean_commit"] in runtime["version"], "runtime Lean version")
        need(digest(read("lake-manifest.json")) == runtime["lake_manifest_sha256"] ==
             "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9", "Lake manifest")
        need(read("lean-toolchain").decode().strip() == "leanprover/lean4:v4.33.1", "toolchain file")
        need(obj("runtime-archive.json") == {"sha256": r["lean_archive_sha256"], "bytes": r["lean_archive_bytes"]}, "release archive receipt")
        for name, expected in r["executable_sha256"].items():
            need(runtime["executables"][name]["sha256"] == expected and
                 obj("setup-executables.json")[name] == runtime["executables"][name], "runtime executable: " + name)
        need(summary["runtime_sha256"] == digest(read("runtime.json")) and
             summary["source_authentication_sha256"] == digest(read("source-authentication.json")), "summary evidence hashes")
        need(summary["session"] == r["session"] and summary["official_checked"] is False
             and summary["stock_verdict"] is None and summary["registered_H2_proved"] is False and summary["root_proved"] is False,
             "summary research-only scope")
        need([x["module"] for x in summary["modules"]] == list(module_rows)[:len(summary["modules"])], "completed prefix order")
        all_axioms = None
        for item in summary["modules"]:
            module = item["module"]
            row = module_rows[module]
            relative = module.replace(".", "/")
            source = read("build/" + relative + ".lean").decode()
            need(item["source_sha256"] == row["sha256"] and item["strict"] is True
                 and item["synchronous"] is True and item["complete"] is True, "module completion scope")
            compiler, kernel = item["compiler"], item["kernel"]
            for record, suffix, timeout in [(compiler, "compile", 2400), (kernel, "kernel", 1800)]:
                label = module.replace(".", "_") + "-" + suffix
                need(record == command_map[label] and record["exit_code"] == 0 and record["timeout_seconds"] == timeout,
                     "successful native command: " + label)
                need(record["cwd"].endswith("/result/build") and record["LEAN_PATH"].split(":")[0] == record["cwd"], "candidate search path")
                need(read(record["stderr"]) == b"", "unexpected native stderr: " + label)
            need(compiler["argv"] == [runtime["executables"]["lean"]["path"], *FLAGS,
                 "-o", relative + ".olean", relative + ".lean"], "exact strict compiler invocation")
            need(kernel["argv"] == [runtime["executables"]["leanchecker"]["path"], "-v", module], "independent kernel invocation")
            need(read(kernel["stdout"]).decode().strip() == "replaying " + module, "native replay output")
            messages = [json.loads(line) for line in read(compiler["stdout"]).decode().splitlines() if line.strip()]
            need(all(x.get("severity") == "information" for x in messages), "strict compiler diagnostics")
            expected_reports = [(i + 1, line.removeprefix("#print axioms ")) for i, line in enumerate(source.splitlines())
                                if line.startswith("#print axioms ")]
            reports = []
            for message in messages:
                text = " ".join(message.get("data", "").split())
                match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
                if not match:
                    continue
                used = [x.strip() for x in (match[2] or "").split(",") if x.strip()]
                line = message.get("pos", {}).get("line")
                need(set(used) <= ALLOWED and (line, match[1]) in expected_reports and
                     message.get("pos", {}).get("column") == 0 and PurePosixPath(message.get("fileName", "")).name == relative.split("/")[-1] + ".lean",
                     "recursive axiom report provenance/whitelist")
                reports.append({"name": match[1], "axioms": used, "report": text, "line": line, "column": 0})
            need([(x["line"], x["name"]) for x in reports] == expected_reports and reports == item["compiler_axiom_reports"], "all source axiom directives accounted for")
            object_prefix = "build/" + relative + ".olean"
            object_names = {x for x in names if x == object_prefix or x.startswith(object_prefix + ".")}
            need({PurePosixPath(x).name: digest(read(x)) for x in object_names} == item["objects"], "complete module sidecar inventory")
            need(read(object_prefix).startswith(b"olean"), "native object format")
            imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source, re.M)
            need(set(item["direct_imports"]) == set(imports), "actual source import inventory")
            for dep, evidence in item["direct_imports"].items():
                if dep in module_rows:
                    dep_file = "build/" + dep.replace(".", "/") + ".olean"
                    need(evidence["sha256"] == digest(read(dep_file)), "compiled local imported object")
                    dep_names = {x for x in names if x == dep_file or x.startswith(dep_file + ".")}
                    need(evidence["objects"] == {PurePosixPath(x).name: digest(read(x)) for x in dep_names}, "local import sidecars")
                else:
                    need(re.fullmatch(r"[0-9a-f]{64}", evidence["sha256"]) is not None and
                         evidence["objects"].get(dep.split(".")[-1] + ".olean") == evidence["sha256"], "recorded genuine cache import hash")
            if module == "RemoteAnnularExpectedTypesL8f5":
                need([x["name"] for x in reports] == r["audit_names"] and len(reports) == 14, "complete fourteen-name audit")
                all_axioms = reports
            base["verified_modules"].append({"module": module, "compiler_exit": 0, "kernel_exit": 0,
                "source_sha256": row["sha256"], "objects": item["objects"]})
        if run["conclusion"] == "success":
            need(summary["complete"] is True and len(base["verified_modules"]) == 11 and all_axioms is not None
                 and summary["audit"] == all_axioms and "failure.json" not in names, "complete hosted success")
            expected_labels = ["extract-W96WeightInput", "runtime-download", "runtime-extract", "mathlib-cache"]
            expected_labels += [module.replace(".", "_") + "-" + kind for module in module_rows for kind in ("compile", "kernel")]
            need(list(command_map) == expected_labels and all(x["exit_code"] == 0 for x in commands), "all twenty-six successful commands")
            base.update(status="AUTHENTICATED_STRICT_AND_KERNEL_SUCCESS", complete=True, recursive_axiom_audit=all_axioms)
        else:
            need(summary["complete"] is False and "failure.json" in names, "honest incomplete failure")
            base.update(status="AUTHENTICATED_NATIVE_FAILURE", failure=obj("failure.json"))
        base["command_count"] = len(commands)
        return base


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("run_metadata", type=Path)
    parser.add_argument("artifact_metadata", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = audit(args.archive, json.loads(args.run_metadata.read_bytes()), json.loads(args.artifact_metadata.read_bytes()))
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: result[k] for k in ["status", "provenance_bound", "run_id", "artifact_id", "complete", "command_count"]
                      if k in result}, sort_keys=True))
