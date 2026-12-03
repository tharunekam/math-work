#!/usr/bin/env python3
"""Check the W04 Green14 H4 proof with the pinned official checker.

Adapted from math-work's W10 verifier (blob ccffd0088e7d9ceaf0fdeeaecb8445d508e87566).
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


TARGET = "Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4"
BASE = Path("research/math-fleet/workers/w04/runs/20261203T0708Z-green14-h4-check/hosted-v1")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_COMMIT = "007c0c6f58b7dec5780920e44b0859e555e7fb6a"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PROOF_SHA256 = "b2c9e384b5ccdbf4994f500b16550fbca21f959b495932c5d2f95237ed22b58f"
SOURCE_COMMIT = "b3d08173145fb6d36ff9e4aac19d74f7dc9d58fa"
SOURCE_PATH = Path("research/math-fleet/workers/w04/runs/20261203T0708Z-green14-h4-check/checkpoint32-v1")
PARENT = TARGET.rsplit(".", 1)[0]
PARENT_MODULE = "R_" + re.sub(r"[^A-Za-z0-9]", "_", PARENT)
EXPECTED_LINT = {"file": "proofs/" + TARGET + ".lean", "type": "step", "problem": TARGET,
                 "theorem": "OMA.solution", "target": "OMA." + PARENT_MODULE + ".H4",
                 "imports": "OMAReductions." + PARENT_MODULE,
                 "prerequisite": "reductions/" + PARENT + ".lean"}
CANONICAL_REDUCTIONS = {
    "reductions/Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.lean": "ff267fc434efa0f859a94a8fad21a4bc5b07cc99",
    "reductions/Green14.W_3_15.R1.H1.R1.H3.R1.lean": "f895eefd72c5b21ac416307cc46073971da5eb63",
    "reductions/Green14.W_3_15.R1.H1.R1.lean": "2c0a6376e4d2cce51693752cfa4972e207118cfc",
    "reductions/Green14.W_3_15.R1.lean": "0606a2112a68884673db272b1bc8ec28829c34e0",
}
TRUSTED_PATHS = {"tools/check.sh", "tools/lint.py", "tools/oma_stage.lean", "tools/oma_audit.lean",
                 "tools/proof_checkout.py", "tools/large_proofs.txt", "data/catalog.json", "data/extra.json",
                 "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json"}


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


def checked_file(root, relative, expected):
    rel = Path(relative)
    require(not rel.is_absolute() and ".." not in rel.parts, "unsafe path: " + relative)
    path = root / rel
    require(path.is_file() and not path.is_symlink(), "missing regular file: " + str(path))
    require(path.resolve().is_relative_to(root.resolve()), "path escapes root: " + relative)
    data = path.read_bytes()
    require("sha256" in expected or "git_blob" in expected, "missing digest: " + relative)
    if "sha256" in expected:
        require(digest(data) == expected["sha256"], "SHA256 mismatch: " + relative)
    if "bytes" in expected:
        require(len(data) == expected["bytes"], "size mismatch: " + relative)
    if "git_blob" in expected:
        require(git_blob(data) == expected["git_blob"], "Git blob mismatch: " + relative)
    return {"path": relative, "bytes": len(data), "sha256": digest(data), "git_blob": git_blob(data)}


def inspect_lint(value, expected):
    require(value.get("ok") is True and value.get("errors") == [], "official lint did not pass")
    for key in ("file", "type", "problem", "theorem", "target", "imports", "prerequisite"):
        require(value.get(key) == expected[key], "lint identity mismatch: " + key)


def validate_request(request):
    require(request["target_id"] == TARGET and request["proof_sha256"] == PROOF_SHA256,
            "this verifier accepts only the reviewed recovered target")
    require(request["expected_lint"] == EXPECTED_LINT, "request does not name the exact recovered theorem")
    by_path = {row["path"]: row for row in request["inputs"]}
    require(len(by_path) == 5 and len(request["inputs"]) == 5
            and set(by_path) == set(CANONICAL_REDUCTIONS) | {EXPECTED_LINT["file"]},
            "request must have exactly the proof and its four canonical ancestor reductions")
    proof = by_path[EXPECTED_LINT["file"]]
    require(proof["git_blob"] == "ef06d5bf5ad061cbefcb36ef73e05da52a9ca77a" and proof["sha256"] == PROOF_SHA256,
            "archived proof identity mismatch")
    require(proof["canonical_blob_at_pin"] is None, "proof is already present at the checker pin")
    for path, blob in CANONICAL_REDUCTIONS.items():
        require(by_path[path]["git_blob"] == by_path[path]["canonical_blob_at_pin"] == blob,
                "canonical ancestor identity mismatch: " + path)
    require(request["source_archive"]["commit"] == SOURCE_COMMIT
            and request["source_archive"]["path"] == SOURCE_PATH.as_posix(), "wrong source archive")
    require(request["checker_commit"] == CHECKER_COMMIT and request["formal_commit"] == FORMAL_COMMIT,
            "checker or runtime pin differs from the reviewed request")
    trusted = request["trusted_checker_files"]
    require(len(trusted) == len(TRUSTED_PATHS) and {r["path"] for r in trusted} == TRUSTED_PATHS,
            "incomplete trusted checker/policy inventory")


def accepted_axioms(verdict, expected, returncode):
    inspect_lint(verdict, expected)
    require(returncode == 0, "official checker exited unsuccessfully")
    require(verdict.get("verdict") == "accepted", "official checker did not accept")
    require(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            "unexpected official acceptance reason")
    log = verdict.get("log", "")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log))
    require(bool(markers), "original verdict lacks the audit marker")
    audit = log[markers[-1].end():].strip()
    name = re.escape("'" + expected["theorem"] + "'")
    reports = re.findall(name + r" (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", audit)
    require(len(reports) == 1, "original verdict lacks an unambiguous final axiom report")
    if re.fullmatch(name + r" does not depend on any axioms", reports[0]):
        return []
    match = re.fullmatch(name + r" depends on axioms: \[([^\]]*)\]", reports[0], re.S)
    require(match is not None, "original verdict lacks an unambiguous final axiom report")
    axioms = {part.strip() for part in match.group(1).split(",") if part.strip()}
    require(axioms <= ALLOWED_AXIOMS, "forbidden axioms: " + ", ".join(sorted(axioms - ALLOWED_AXIOMS)))
    return sorted(axioms)


def invoke(command, cwd, results, label, env, timeout):
    started = time.monotonic()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        timer = ["/usr/bin/time", "-v", "-o", str(results / (label + ".resources.log")), "--"]
        process = subprocess.Popen(timer + command, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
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
    require(git(formal, "rev-parse", "HEAD") == FORMAL_COMMIT, "Formal Conjectures commit changed")
    require((formal / "lean-toolchain").read_text().strip() == request["runtime"]["lean_toolchain"],
            "Lean toolchain mismatch")
    raw = (formal / "lake-manifest.json").read_bytes()
    require(digest(raw) == request["runtime"]["lake_manifest_sha256"], "dependency manifest mismatch")
    lock = json.loads(raw)
    expected = request["runtime"]["packages"]
    require({p["name"]: p["rev"] for p in lock["packages"]} == expected and len(expected) == 9,
            "nine-package dependency lock changed")
    actual = {name: git(formal / ".lake/packages" / name, "rev-parse", "HEAD") for name in expected}
    require(actual == expected, "installed dependency commit mismatch")
    return {"formal_commit": FORMAL_COMMIT, "lake_manifest_sha256": digest(raw), "packages": actual}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    source = args.source.resolve()
    base = evidence / BASE
    request = read_json(base / "request.json")
    outcome = {"schema_version": 1, "target": TARGET, "status": "infrastructure_fault",
               "proof_sha256": PROOF_SHA256, "checker_commit": CHECKER_COMMIT,
               "source_commit": SOURCE_COMMIT, "formal_commit": FORMAL_COMMIT,
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID")}
    try:
        validate_request(request)
        require(git(checker, "rev-parse", "HEAD") == CHECKER_COMMIT, "checker checkout is at the wrong commit")
        require(git(evidence, "rev-parse", "HEAD") == outcome["github_sha"], "request revision mismatch")
        require(git(source, "rev-parse", "HEAD") == SOURCE_COMMIT, "archive revision mismatch")
        for name in ("request.json", "verify.py"):
            shutil.copyfile(base / name, results / name)
        shutil.copyfile(evidence / ".github/workflows/w04-green14-h4-check.yml", results / "workflow.yml")
        archive = source / SOURCE_PATH
        for receipt in request["source_archive"]["receipts"]:
            checked_file(archive, receipt["path"], receipt)
            shutil.copyfile(archive / receipt["path"], results / Path(receipt["path"]).name)
        original = read_json(archive / "evidence/checker-inputs.json")
        require(original["upstream_main"] == CHECKER_COMMIT, "original checker receipt pin mismatch")
        for path, expected in original["files"].items():
            checked_file(checker, path, expected)
        for row in request["trusted_checker_files"]:
            require(git(checker, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                    "trusted policy hash is not from the pinned commit: " + row["path"])
        before = [checked_file(checker, row["path"], row) for row in request["trusted_checker_files"]]
        write_json(results / "checker-before.json", before)
        inputs = []
        for row in request["inputs"]:
            path = row["path"]
            existing = git(checker, "ls-tree", "HEAD", "--", path)
            actual_blob = existing.split()[2] if existing else None
            require(actual_blob == row["canonical_blob_at_pin"], "canonical inventory mismatch: " + path)
            if path == EXPECTED_LINT["file"]:
                checked_file(archive, path, row)
                destination = checker / path
                require(not destination.exists(), "preexisting candidate source")
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(archive / path, destination)
            inputs.append(checked_file(checker, path, row))
            archived = results / "inputs" / path
            archived.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(checker / path, archived)
        write_json(results / "inputs-before.json", inputs)
        catalog = read_json(checker / "data/catalog.json")
        require(catalog["meta"]["upstreamCommit"] == FORMAL_COMMIT, "official catalog dependency pin changed")
        env = os.environ.copy()
        for key in list(env):
            if key.startswith("OMA_"):
                env.pop(key)
        env["OMA_FC"] = str(formal)
        write_json(results / "checker-environment.json", {"OMA_FC": str(formal), "other_OMA_variables": []})
        # One private runtime lock covers package acquisition, builds, and checking.
        with (formal / "runtime.lock").open("w") as lock:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            require(git(formal, "rev-parse", "HEAD") == FORMAL_COMMIT, "wrong Formal Conjectures checkout")
            require(digest((formal / "lake-manifest.json").read_bytes()) == request["runtime"]["lake_manifest_sha256"],
                    "dependency lock differs before cache acquisition")
            require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 900) == 0,
                    "pinned dependency/cache setup failed")
            runtime_before = runtime_snapshot(formal, request)
            write_json(results / "runtime-before.json", runtime_before)
            require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
            version = (results / "lean-version.stdout.log").read_text()
            compiler_commit = request["runtime"]["lean_compiler_commit"]
            require(compiler_commit == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
                    "unexpected requested Lean compiler commit")
            require(re.search(r"\bversion 4\.33\.1\b", version) is not None
                    and re.search(r"\bcommit " + re.escape(compiler_commit) + r"\b", version) is not None,
                    "unexpected Lean compiler identity")
            lint_rc = invoke(["python3", "-I", "tools/lint.py", request["expected_lint"]["file"], "data/catalog.json"],
                             checker, results, "lint", env, 60)
            require(lint_rc == 0, "official lint rejected the unchanged source")
            inspect_lint(read_json(results / "lint.stdout.log"), request["expected_lint"])
            rc = invoke(["bash", "tools/check.sh", request["expected_lint"]["file"], str(results / "verdict.json")],
                        checker, results, "official-check", env, 3150)
            outcome["official_checker_exit_code"] = rc
            verdict_path = results / "verdict.json"
            if verdict_path.is_file():
                outcome["official_verdict_sha256"] = digest(verdict_path.read_bytes())
                outcome["official_verdict"] = read_json(verdict_path).get("verdict")
            # Never alter the checker, relax its environment, or rewrite its original verdict/logs.
            after = [checked_file(checker, row["path"], row) for row in request["trusted_checker_files"]]
            require(before == after, "trusted checker inputs changed during execution")
            write_json(results / "checker-after.json", after)
            staged = []
            for row in request["inputs"]:
                if row["path"] == EXPECTED_LINT["file"]:
                    checked_file(archive, row["path"], row)
                staged.append(checked_file(checker, row["path"], row))
                if row["path"].startswith("reductions/"):
                    module = "OMAReductions/R_" + re.sub(r"[^A-Za-z0-9]", "_", Path(row["path"]).stem) + ".lean"
                    checked_file(formal, module, row)
            write_json(results / "staged-inputs-after.json", staged)
            runtime_after = runtime_snapshot(formal, request)
            require(runtime_before == runtime_after, "runtime dependency identities changed")
            write_json(results / "runtime-after.json", runtime_after)
            verdict = read_json(verdict_path)
            outcome["status"] = {"rejected": "checker_rejected", "fault": "checker_fault"}.get(
                verdict.get("verdict"), "infrastructure_fault")
            outcome["axioms"] = accepted_axioms(verdict, request["expected_lint"], rc)
            outcome["status"] = "accepted_independent_check"
            outcome["proof_sha256"] = PROOF_SHA256
            outcome["scope"] = "Exact H4 leaf, all four ancestors from canonical upstream, verified by the official checker."
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        write_json(results / "result.json", outcome)
        sums = []
        for path in sorted(results.rglob("*")):
            if path.is_file() and path.name != "SHA256SUMS":
                sums.append(digest(path.read_bytes()) + "  " + path.relative_to(results).as_posix())
        (results / "SHA256SUMS").write_text("\n".join(sums) + "\n")
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["status"] == "accepted_independent_check" else 1


if __name__ == "__main__":
    sys.exit(main())
