#!/usr/bin/env python3
"""Run an immutable one-proof request through the unmodified official checker.

This driver does not adjudicate mathematics. It preserves the original checker
verdict and only records official_checked after checking that verdict, identity,
source bytes, dependencies, and final nonce-bound axiom report agree.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TRUSTED_PATHS = {
    "tools/check.sh", "tools/lint.py", "tools/oma_stage.lean", "tools/oma_audit.lean",
    "tools/proof_checkout.py", "tools/large_proofs.txt", "data/catalog.json",
    "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json",
}
SOURCE_PATH = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean\Z")
COMMIT = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def safe_relative(relative):
    path = Path(relative)
    require(bool(relative) and not path.is_absolute() and ".." not in path.parts,
            "unsafe relative path: " + relative)
    return path


def checked_file(root, relative, expected):
    path = root / safe_relative(relative)
    require(path.is_file() and not path.is_symlink(), "missing regular file: " + str(path))
    require(path.resolve().is_relative_to(root.resolve()), "path escapes root: " + relative)
    data = path.read_bytes()
    require("sha256" in expected or "git_blob" in expected, "missing digest: " + relative)
    for key, actual in (("sha256", digest(data)), ("git_blob", git_blob(data)), ("bytes", len(data))):
        if key in expected:
            require(actual == expected[key], key + " mismatch: " + relative)
    return {"path": relative, "bytes": len(data), "sha256": digest(data), "git_blob": git_blob(data)}


def inspect_lint(value, expected):
    require(value.get("ok") is True and value.get("errors") == [], "official lint did not pass")
    for key in ("file", "type", "problem", "theorem", "target", "imports", "prerequisite"):
        require(key in expected, "expected lint omits " + key)
        require(value.get(key) == expected[key], "lint identity mismatch: " + key)
    for key in ("skipAxiomsOf", "placeholders", "hypotheses"):
        require(value.get(key) == expected.get(key), "lint obligation mismatch: " + key)


def validate_request(request):
    require(request.get("schema_version") == 2, "unsupported request schema")
    require(request["checker_repository"] == "lefttosolve2/open-math-agents", "wrong checker repository")
    require(request["formal_repository"] == "google-deepmind/formal-conjectures", "wrong formal repository")
    for key in ("checker_commit", "formal_commit"):
        require(COMMIT.fullmatch(request[key]) is not None, "nonimmutable " + key)
    expected = request["expected_lint"]
    target = request["target_id"]
    require(expected["problem"] == target and expected["file"] == "proofs/" + target + ".lean",
            "request is not a proof of its exact target")
    require(SOURCE_PATH.fullmatch(expected["file"]) is not None, "invalid proof path")
    trusted = request["trusted_checker_files"]
    require(len(trusted) == len(TRUSTED_PATHS) and {r["path"] for r in trusted} == TRUSTED_PATHS,
            "incomplete official checker and policy inventory")
    for row in trusted:
        require(COMMIT.fullmatch(row["git_blob"]) is not None, "invalid policy blob")
    inputs = request["inputs"]
    require(len({r["path"] for r in inputs}) == len(inputs), "duplicate staged path")
    require(len({r["input_path"] for r in inputs}) == len(inputs), "duplicate archived path")
    candidates = [r for r in inputs if r["origin"] == "candidate"]
    require(len(candidates) == 1 and candidates[0]["path"] == expected["file"],
            "request must contain exactly one candidate proof")
    require(candidates[0]["sha256"] == request["proof_sha256"], "proof hash disagrees")
    for row in inputs:
        require(SOURCE_PATH.fullmatch(row["path"]) is not None, "invalid input path")
        safe_relative(row["input_path"])
        require(SHA256.fullmatch(row["sha256"]) is not None, "invalid source digest")
        if row["origin"] == "candidate":
            require(row["canonical_blob_at_pin"] is None, "candidate target already has a canonical proof")
        else:
            require(row["origin"] == "canonical" and row["path"].startswith(("reductions/", "statements/")),
                    "prerequisites must be unchanged canonical sources")
            require(row["canonical_blob_at_pin"] == row["git_blob"], "noncanonical prerequisite")
    if expected["prerequisite"]:
        require(expected["prerequisite"] in {r["path"] for r in inputs}, "required prerequisite omitted")
    safe_relative(request["packet_path"])
    require(re.fullmatch(r"[A-Za-z0-9_./-]+", request["packet_path"]), "invalid packet path")
    require(re.fullmatch(r"\.github/workflows/[A-Za-z0-9_.-]+\.ya?ml", request["workflow_path"]),
            "invalid workflow path")


def accepted_axioms(verdict, expected, returncode):
    inspect_lint(verdict, expected)
    require(returncode == 0, "official checker exited unsuccessfully")
    require(verdict.get("verdict") == "accepted", "official checker did not accept")
    require(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            "unexpected official acceptance reason")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", verdict.get("log", "")))
    require(bool(markers), "original verdict lacks the final audit marker")
    audit = verdict["log"][markers[-1].end():].strip()
    name = re.escape("'" + expected["theorem"] + "'")
    reports = re.findall(name + r" (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", audit)
    require(len(reports) == 1, "original verdict lacks an unambiguous final axiom report")
    if re.fullmatch(name + r" does not depend on any axioms", reports[0]):
        return []
    match = re.fullmatch(name + r" depends on axioms: \[([^\]]*)\]", reports[0], re.S)
    require(match is not None, "invalid axiom report")
    axioms = {part.strip() for part in match.group(1).split(",") if part.strip()}
    require(axioms <= ALLOWED_AXIOMS, "forbidden axioms: " + ", ".join(sorted(axioms - ALLOWED_AXIOMS)))
    return sorted(axioms)


def invoke(command, cwd, results, label, env, timeout):
    started = time.monotonic()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
        timed_out = False
        try:
            rc = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            rc = 124
    record = {"argv": command, "cwd": str(cwd), "exit_code": rc,
              "elapsed_seconds": round(time.monotonic() - started, 3), "timed_out": timed_out}
    write_json(results / (label + ".invocation.json"), record)
    return rc


def runtime_snapshot(formal, request):
    require(git(formal, "rev-parse", "HEAD") == request["formal_commit"], "Formal Conjectures commit changed")
    require((formal / "lean-toolchain").read_text().strip() == request["runtime"]["lean_toolchain"],
            "Lean toolchain mismatch")
    raw = (formal / "lake-manifest.json").read_bytes()
    require(digest(raw) == request["runtime"]["lake_manifest_sha256"], "dependency manifest mismatch")
    expected = request["runtime"]["packages"]
    packages = json.loads(raw)["packages"]
    require(len(packages) == len(expected) and {p["name"]: p["rev"] for p in packages} == expected,
            "dependency lock changed")
    actual = {}
    for name, revision in expected.items():
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name) is not None, "invalid package name")
        package = formal / ".lake/packages" / name
        actual[name] = git(package, "rev-parse", "HEAD")
        require(actual[name] == revision, "installed dependency commit mismatch: " + name)
        require(not git(package, "diff", "--name-only", "HEAD", "--"), "modified tracked package source: " + name)
    changed = git(formal, "diff", "--name-only", "HEAD", "--").splitlines()
    require(set(changed) <= {"lakefile.toml"}, "unexpected tracked Formal Conjectures modification")
    return {"formal_commit": request["formal_commit"], "lake_manifest_sha256": digest(raw), "packages": actual}


def source_module(path):
    parent, prefix = ("OMAReductions", "R_") if path.startswith("reductions/") else ("OMAStatements", "S_")
    return parent + "/" + prefix + re.sub(r"[^A-Za-z0-9]", "_", Path(path).stem) + ".lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--packet", required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    outcome = {"schema_version": 2, "status": "infrastructure_fault", "official_checked": False,
               "upstream_merged": False, "github_sha": os.environ.get("GITHUB_SHA"),
               "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        base = evidence / safe_relative(args.packet)
        require(base.resolve().is_relative_to(evidence), "packet escapes evidence checkout")
        request = read_json(base / "request.json")
        validate_request(request)
        require(request["packet_path"] == args.packet, "unexpected packet location")
        outcome.update(target_id=request["target_id"], proof_sha256=request["proof_sha256"],
                       checker_commit=request["checker_commit"], formal_commit=request["formal_commit"])
        evidence_head = git(evidence, "rev-parse", "HEAD")
        if os.environ.get("GITHUB_SHA"):
            require(evidence_head == os.environ["GITHUB_SHA"], "evidence checkout differs from workflow commit")
        outcome["evidence_commit"] = evidence_head
        require(git(checker, "rev-parse", "HEAD") == request["checker_commit"], "wrong official checker commit")
        for name in ("request.json", "verify.py"):
            shutil.copyfile(base / name, results / name)
        shutil.copyfile(evidence / request["workflow_path"], results / "workflow.yml")
        require(not git(formal, "diff", "--name-only", "HEAD", "--"), "Formal Conjectures checkout starts modified")
        require(digest((base / "inputs/runtime/elan-init.sh").read_bytes()) == request["runtime"]["elan_installer_sha256"],
                "archived installer differs from its pin")
        for row in request["trusted_checker_files"]:
            require(git(checker, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                    "policy blob is not from pinned commit: " + row["path"])
        before = [checked_file(checker, row["path"], row) for row in request["trusted_checker_files"]]
        write_json(results / "checker-before.json", before)
        # Full-tree collision checks retain the official staging module identity.
        canonical_paths = git(checker, "ls-tree", "-r", "--name-only", "HEAD", "--", "reductions", "statements").splitlines()
        module_sources = {}
        for path in canonical_paths:
            if path.endswith(".lean"):
                module_sources.setdefault(source_module(path), []).append(path)
        input_before = []
        for row in request["inputs"]:
            input_before.append(checked_file(base, row["input_path"], row))
            archive = results / row["input_path"]
            archive.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / row["input_path"], archive)
            existing = git(checker, "ls-tree", "HEAD", "--", row["path"])
            actual_blob = existing.split()[2] if existing else None
            require(actual_blob == row["canonical_blob_at_pin"], "canonical input inventory changed: " + row["path"])
            if row["origin"] == "canonical":
                require(module_sources.get(source_module(row["path"])) == [row["path"]],
                        "ambiguous canonical Lean module: " + row["path"])
            destination = checker / row["path"]
            if destination.exists():
                checked_file(checker, row["path"], row)
            else:
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(base / row["input_path"], destination)
        write_json(results / "inputs-before.json", input_before)
        require(read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] == request["formal_commit"],
                "official catalog requires a different runtime")
        env = {key: value for key, value in os.environ.items()
               if not key.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_")) and key not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        env["OMA_FC"] = str(formal)
        write_json(results / "checker-environment.json", {"OMA_FC": str(formal), "other_OMA_variables": [],
                   "runner_os": sys.platform, "python_version": sys.version,
                   "environment_value_hashes": {k: digest(v.encode()) for k, v in sorted(env.items())}})
        # All package acquisition, compilation and checking share this runtime lock.
        with (formal / "runtime.lock").open("w") as lock:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            require(git(formal, "rev-parse", "HEAD") == request["formal_commit"], "wrong formal checkout")
            require(digest((formal / "lake-manifest.json").read_bytes()) == request["runtime"]["lake_manifest_sha256"],
                    "dependency lock differs before cache acquisition")
            require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0,
                    "pinned dependency and cache setup failed")
            runtime_before = runtime_snapshot(formal, request)
            write_json(results / "runtime-before.json", runtime_before)
            require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
            version = (results / "lean-version.stdout.log").read_text()
            toolchain_version = request["runtime"]["lean_toolchain"].rsplit(":v", 1)[-1]
            require("version " + toolchain_version in version and request["runtime"]["lean_compiler_commit"][:8] in version,
                    "unexpected Lean compiler identity")
            require(invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0, "compiler location failed")
            compiler = Path((results / "lean-location.stdout.log").read_text().strip())
            write_json(results / "compiler.json", {"path": str(compiler), "sha256": digest(compiler.read_bytes()),
                                                   "version": version.strip()})
            lint_rc = invoke(["python3", "-I", "tools/lint.py", request["expected_lint"]["file"], "data/catalog.json"],
                             checker, results, "lint", env, 90)
            require(lint_rc == 0, "official lint rejected the candidate source")
            inspect_lint(read_json(results / "lint.stdout.log"), request["expected_lint"])
            rc = invoke(["bash", "tools/check.sh", request["expected_lint"]["file"], str(results / "verdict.json")],
                        checker, results, "official-check", env, 3150)
            # The raw verdict and command logs are never edited or replaced.
            outcome["official_checker_exit_code"] = rc
            verdict = read_json(results / "verdict.json")
            outcome["official_verdict"] = verdict.get("verdict")
            outcome["status"] = {"rejected": "checker_rejected", "fault": "checker_fault"}.get(
                verdict.get("verdict"), "infrastructure_fault")
            after = [checked_file(checker, row["path"], row) for row in request["trusted_checker_files"]]
            require(before == after, "trusted checker inputs changed during execution")
            write_json(results / "checker-after.json", after)
            staged = []
            for row in request["inputs"]:
                checked_file(base, row["input_path"], row)
                staged.append(checked_file(checker, row["path"], row))
                if row["origin"] == "canonical":
                    checked_file(formal, source_module(row["path"]), row)
            write_json(results / "staged-inputs-after.json", staged)
            runtime_after = runtime_snapshot(formal, request)
            require(runtime_before == runtime_after, "runtime dependency identities changed")
            write_json(results / "runtime-after.json", runtime_after)
            (results / "official-lakefile.diff").write_text(git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
            outcome["axioms"] = accepted_axioms(verdict, request["expected_lint"], rc)
            outcome["verdict_sha256"] = digest((results / "verdict.json").read_bytes())
            outcome["status"] = "official_checked"
            outcome["official_checked"] = True
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        write_json(results / "result.json", outcome)
        sums = [digest(p.read_bytes()) + "  " + p.relative_to(results).as_posix()
                for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(sums) + "\n")
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["official_checked"] else 1


if __name__ == "__main__":
    sys.exit(main())
