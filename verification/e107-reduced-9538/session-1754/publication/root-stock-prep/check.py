#!/usr/bin/env python3
"""Check one unchanged Root reduction with the pinned, unmodified official stock checker."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fingerprint(path):
    return identity(path.read_bytes())


def need(value, message):
    if not value:
        raise ValueError(message)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def relative(value):
    path = Path(value)
    need(isinstance(value, str) and not path.is_absolute()
         and ".." not in path.parts and path.as_posix() == value, "Unsafe relative path")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    for name in ("controls", "sources", "upstream", "formal", "lean_bin", "bootstrap_report", "output"):
        parser.add_argument("--" + name.replace("_", "-"), type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    summary = {"schema": "e107-root-official-stock-result-v1",
               "session_id": "sess-20261214-0557-1754", "complete": False,
               "stock_accepted": False, "independently_authenticated": False,
               "scope": "One conditional Root R2 reduction only; no child proof, full H2 or publication claim.",
               "commands": [], "failure": None,
               "github": {k: os.environ.get(k) for k in
                          ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
                           "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA")}}
    raw = output / "raw"
    raw.mkdir()

    def save():
        write_json(output / "result.json", summary)

    def command(label, argv, cwd, env, seconds=60):
        stdout, stderr, resources = [raw / (label + suffix)
                                    for suffix in (".stdout", ".stderr", ".resources")]
        executed = ["/usr/bin/time", "-v", "-o", str(resources),
                    "timeout", "--kill-after=30s", str(seconds) + "s", *map(str, argv)]
        record = {"label": label, "argv": list(map(str, argv)), "executed_argv": executed,
                  "cwd": str(cwd), "started_at_utc": datetime.now(timezone.utc).isoformat(),
                  "timeout_seconds": seconds, "kill_grace_seconds": 30, "completed": False}
        summary["commands"].append(record)
        write_json(raw / (label + ".json"), record)
        save()
        began = time.monotonic()
        with stdout.open("wb") as out, stderr.open("wb") as err:
            proc = subprocess.run(executed, cwd=cwd, env=env, stdout=out, stderr=err)
        record.update(completed=True, exit_code=proc.returncode,
                      seconds=time.monotonic() - began)
        for key, path in (("stdout", stdout), ("stderr", stderr), ("resources", resources)):
            record[key] = dict(path=path.relative_to(output).as_posix(), **fingerprint(path))
        write_json(raw / (label + ".json"), record)
        save()
        print(label, proc.returncode, flush=True)
        return stdout.read_bytes(), stderr.read_bytes(), record

    def read_command(label, argv, cwd, env):
        stdout, _, record = command(label, argv, cwd, env)
        need(record["exit_code"] == 0, "Metadata command failed: " + label)
        return stdout

    def copy(source, destination):
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        need(source.read_bytes() == destination.read_bytes(), "Evidence copy differs")

    try:
        request_bytes = args.request.read_bytes()
        copy(args.request, output / "provenance/request.json")
        copy(Path(__file__).resolve(), output / "provenance/check.py")
        request = json.loads(request_bytes)
        need(request.get("schema") == "e107-root-stock-first-wave-v1"
             and request.get("enabled") is True, "Reviewed stock request is disabled or has the wrong schema")
        need(request["session_id"] == summary["session_id"], "Wrong owning session")
        need(all(summary["github"].values()), "Missing actual hosted run identity")
        controls, sources, upstream, formal, lean_bin = (
            p.resolve() for p in (args.controls, args.sources, args.upstream, args.formal, args.lean_bin))
        env = dict(os.environ)
        for name in ("OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE",
                     "OMA_LINT_MERGED", "LEAN_PATH", "LEAN_SYSROOT"):
            need(not env.get(name), "Unexpected inherited checker setting: " + name)
        env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
        expected_heads = {"controls": summary["github"]["GITHUB_SHA"],
                          "sources": request["source"]["commit"],
                          "upstream": request["upstream"]["commit"],
                          "formal": request["runtime"]["commit"]}
        checkouts = {"controls": controls, "sources": sources, "upstream": upstream, "formal": formal}
        for name, checkout in checkouts.items():
            head = read_command(name + "-head", ["git", "rev-parse", "HEAD"], checkout, env).decode().strip()
            need(head == expected_heads[name], "Wrong immutable " + name + " checkout")
            need(read_command(name + "-tracked-clean", ["git", "diff", "--name-only", "HEAD", "--"],
                              checkout, env) == b"", "Tracked " + name + " source changed")
        summary["checkouts"] = expected_heads
        request_relative = args.request.resolve().relative_to(controls).as_posix()
        need(read_command("request-committed", ["git", "show", "HEAD:" + request_relative],
                          controls, env) == request_bytes, "Uncommitted reviewed request")
        for row in request["controls"]:
            path = controls / relative(row["path"])
            need(fingerprint(path) == {k: row[k] for k in ("bytes", "sha256", "git_blob")},
                 "Executing control differs: " + row["path"])
            committed = read_command("control-" + path.name.replace(".", "-"),
                                     ["git", "show", "HEAD:" + row["path"]], controls, env)
            need(committed == path.read_bytes(), "Uncommitted executing control")
            copy(path, output / "provenance" / path.name)
        actual_workflow = controls / relative(request["workflow_path"])
        template = controls / relative(request["workflow_template_path"])
        need(actual_workflow.read_bytes() == template.read_bytes(), "Installed workflow differs from reviewed template")
        need(read_command("workflow-committed", ["git", "show", "HEAD:" + request["workflow_path"]],
                          controls, env) == actual_workflow.read_bytes(), "Uncommitted workflow")
        copy(actual_workflow, output / "provenance/executed-workflow.yml")
        summary["reviewed_request"] = identity(request_bytes)
        summary["workflow"] = fingerprint(actual_workflow)
        need(request["execution"] == {"stock_options_unchanged": True,
             "stock_stage_timeout_seconds": 60, "stock_build_timeout_seconds": 1200,
             "stock_submission_timeout_seconds": 1800, "stock_outer_timeout_seconds": 3600,
             "outer_kill_grace_seconds": 30}, "Stock command limits changed")
        need(read_command("upstream-tools-tree", ["git", "rev-parse", "HEAD:tools"],
                          upstream, env).decode().strip() == request["upstream"]["tools_tree"],
             "Wrong entire upstream tools tree")
        all_inputs = request["upstream"]["trusted_files"] + request["canonical"]

        def snapshot():
            found = {}
            for row in all_inputs:
                path = upstream / relative(row["path"])
                actual = fingerprint(path)
                need(actual == {k: row[k] for k in actual}, "Trusted input differs: " + row["path"])
                found[row["path"]] = actual
            return found

        summary["inputs_before"] = snapshot()
        for row in all_inputs:
            copy(upstream / relative(row["path"]), output / "inputs/upstream" / relative(row["path"]))
        source = request["source"]
        candidate = request["candidate"]
        original = sources / relative(source["path"])
        source_identity = {k: source[k] for k in ("bytes", "sha256", "git_blob")}
        need(fingerprint(original) == source_identity, "Original Root source differs")
        need(read_command("source-committed", ["git", "show", "HEAD:" + source["path"]],
                          sources, env) == original.read_bytes(), "Original Root is not the pinned source")
        need(source["bytes"] <= 512 * 1024, "Root exceeds the unchanged upstream file cap")
        target = upstream / relative(candidate["path"])
        need(not target.exists(), "Candidate already exists in the clean submission checkout")
        need(read_command("candidate-tree-absence", ["git", "ls-tree", "HEAD", "--", candidate["path"]],
                          upstream, env) == b"", "Candidate already exists in the upstream Git tree")
        need(read_command("upstream-untracked-before", ["git", "ls-files", "--others", "--exclude-standard"],
                          upstream, env) == b"", "Untracked files contaminate the clean upstream checkout")
        expected_reductions = {row["path"] for row in request["canonical"]}
        actual_reductions = {p.relative_to(upstream).as_posix()
                             for p in (upstream / "reductions").glob("*.lean")}
        need(actual_reductions == expected_reductions, "Unexpected source prefix in the stock checkout")
        for library in ("OMAStatements", "OMAReductions"):
            need(not (formal / library).exists()
                 and not (formal / ".lake/build/lib/lean" / library).exists(),
                 "Fresh stock runtime contains prior OMA source or object modules")
        runtime = request["runtime"]
        need((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
             "Wrong formal toolchain")
        need(fingerprint(formal / "lake-manifest.json")["sha256"] == runtime["lake_manifest_sha256"],
             "Wrong exact dependency manifest")
        for exe, key in (("lean", "compiler_sha256"), ("lake", "lake_sha256"),
                         ("leanchecker", "leanchecker_sha256")):
            need(fingerprint(lean_bin / exe)["sha256"] == runtime[key], "Wrong official runtime executable")
        version = read_command("lean-version", [lean_bin / "lean", "--version"], formal, env).decode().strip()
        need("version 4.33.1," in version and runtime["lean_commit"] in version, "Wrong Lean version/commit")
        summary["runtime"] = dict(runtime, observed_version=version)
        setup_bytes = args.bootstrap_report.read_bytes()
        setup = json.loads(setup_bytes)
        need(setup.get("complete") is True and setup.get("executed") is True
             and setup.get("runtime") == runtime, "Official standard runtime bootstrap did not complete")
        need(setup.get("recipe") == {k: request["runtime_setup"]["recipe"][k]
                                    for k in ("bytes", "sha256", "git_blob")}, "Wrong executed bootstrap recipe")
        need(setup.get("reviewed_request") == identity(request_bytes), "Bootstrap used a different reviewed request")
        need(setup.get("github") == {k: summary["github"][k] for k in setup.get("github", {})}
             and set(setup.get("github", {})) ==
             {"GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA"},
             "Bootstrap belongs to another hosted execution")
        need(setup.get("lean_archive_sha256") == runtime["lean_archive_sha256"]
             and setup.get("official_archive_digest_verified") is True,
             "Official archive was not authenticated by the executed recipe")
        need(setup.get("lean_bin") == str(lean_bin), "Bootstrap installed a different runtime directory")
        need(setup.get("commands") and all(c.get("completed") and c.get("exit_code") == 0
                                         for c in setup["commands"]), "Bootstrap command failed")
        copy(args.bootstrap_report, output / "runtime/bootstrap-receipt.json")
        summary["bootstrap_receipt"] = identity(setup_bytes)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            copy(formal / name, output / "runtime/before" / name)
        copy(original, target)
        copy(original, output / "candidate" / relative(candidate["path"]))
        summary["candidate"] = dict(source_identity, upstream_path=candidate["path"],
                                    source_commit=source["commit"], source_path=source["path"])
        stock_env = dict(env, OMA_FC=str(formal))
        summary["stock_environment"] = {"OMA_FC": str(formal),
                                       "OMA_NO_LOCAL_CHECKS": env.get("OMA_NO_LOCAL_CHECKS")}
        verdict_path = output / "stock/verdict.json"
        verdict_path.parent.mkdir()
        _, _, record = command("stock-root", ["bash", "tools/check.sh", candidate["path"], str(verdict_path)],
                                upstream, stock_env, 3600)
        if verdict_path.is_file():
            verdict = json.loads(verdict_path.read_bytes())
            summary["verdict"] = verdict
            summary["verdict_identity"] = fingerprint(verdict_path)
        else:
            verdict = {}
        save()
        need(record["exit_code"] == 0, "Unmodified official stock command failed")
        need(verdict.get("file") == candidate["path"] and verdict.get("ok") is True
             and verdict.get("errors") == [], "Wrong source or static verdict")
        for key, value in candidate["expected"].items():
            need(verdict.get(key) == value, "Official stock verdict differs: " + key)
        need(verdict.get("hypotheses") == candidate["hypotheses"], "Wrong four literal Root hypotheses")
        log = verdict.get("log", "")
        markers = re.findall(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log)
        need("OMA guard: ok" in log and len(markers) == 1, "Official statement guard or nonce missing")
        pattern = (r"'" + re.escape(candidate["expected"]["theorem"]) +
                   r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
        reports = list(re.finditer(pattern, log))
        need(len(reports) == 1 and reports[0].start() > log.index(markers[0]),
             "Wrong final named axiom report")
        axioms = [a.strip() for a in (reports[0].group(1) or "").split(",") if a.strip()]
        need(set(axioms) <= ALLOWED, "Forbidden axiom in Root")
        need(fingerprint(target) == source_identity and fingerprint(original) == source_identity,
             "Candidate changed during official checking")
        summary["inputs_after"] = snapshot()
        need(summary["inputs_after"] == summary["inputs_before"], "Trusted checker inputs changed")
        need(read_command("upstream-tracked-after", ["git", "diff", "--name-only", "HEAD", "--"],
                          upstream, env) == b"", "Official upstream source changed")
        need(read_command("upstream-untracked-after", ["git", "ls-files", "--others", "--exclude-standard"],
                          upstream, env).decode().splitlines() == [candidate["path"]],
             "Clean submission tree contains more than the sole Root candidate")
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            copy(formal / name, output / "runtime/after" / name)
        summary.update(complete=True, stock_accepted=True, axioms=axioms,
                       result="Unchanged official checker accepted the exact conditional Root R2 reduction.",
                       historical_source_and_author_annotations_preserved=True)
        return 0
    except Exception as error:
        summary["failure"] = str(error)
        return 1
    finally:
        save()
        print(json.dumps({"complete": summary["complete"], "stock_accepted": summary["stock_accepted"],
                          "failure": summary["failure"]}, sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(main())
