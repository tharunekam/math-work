#!/usr/bin/env python3
"""Check one unchanged recovered Green14 proof with the pinned official checker."""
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


TARGET = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.H4.R1.H2"
BASE = Path("research/math-fleet/workers/w10/runs/20261203-publication-recovery/pending-proof-check")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_COMMIT = "5c70424381b568311d4737d36992f205aa83d756"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PROOF_SHA256 = "937326fe7c16afc999a46dd01b35ef33e5c3450a1dec8ac405d1d54113b02551"
PARENT = TARGET.rsplit(".", 1)[0]
PARENT_MODULE = "R_" + re.sub(r"[^A-Za-z0-9]", "_", PARENT)
EXPECTED_LINT = {"file": "proofs/" + TARGET + ".lean", "type": "step", "problem": TARGET,
                 "theorem": "OMA.solution", "target": "OMA." + PARENT_MODULE + ".H2",
                 "imports": "OMAReductions." + PARENT_MODULE,
                 "prerequisite": "reductions/" + PARENT + ".lean"}
ARCHIVED_REDUCTIONS = {
    "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2": "23a907694e6d7b086ae336f366748eb8f42df5b739a3f77e91fcecabffae7cfb",
    "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1": "956281714816e8eec8e2c0504fe671b8634f3fb4a057eaf361a4fe3fe3451dda",
    "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1": "1153032f92b03e898e3aade343cd718da8b15962e7b4950c1d40269e5a4112cb",
    "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.H4.R1": "d173e47c725de2ce7edbb433474e6e066b2febbe16459f21dd2af68516e39ac1",
}
CANONICAL_REDUCTIONS = ["Green14.W_3_15.R1", "Green14.W_3_15.R1.H1.R1",
                        "Green14.W_3_15.R1.H1.R1.H2.R1", "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1"]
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
    fixed_hashes = {"reductions/" + key + ".lean": value for key, value in ARCHIVED_REDUCTIONS.items()}
    fixed_hashes[EXPECTED_LINT["file"]] = PROOF_SHA256
    required_paths = set(fixed_hashes) | {"reductions/" + key + ".lean" for key in CANONICAL_REDUCTIONS}
    require(len(by_path) == len(request["inputs"]) and set(by_path) == required_paths,
            "request must contain exactly the reviewed proof and eight ancestor reductions")
    for path, sha in fixed_hashes.items():
        require(by_path[path]["sha256"] == sha, "recovered input differs from the reviewed archive: " + path)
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
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    base = evidence / BASE
    request = read_json(base / "request.json")
    outcome = {"schema_version": 1, "target": TARGET, "status": "infrastructure_fault",
               "canonical_accepted": False, "publication_eligibility": "unconfirmed",
               "publication_blocker": "The public pending/ownership lookup returned HTTP403; no submission is authorized by this check.",
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID")}
    try:
        validate_request(request)
        require(git(checker, "rev-parse", "HEAD") == CHECKER_COMMIT, "checker checkout is at the wrong commit")
        for name in ("request.json", "verify.py", "inputs/archive-selection.json", "inputs/canonical-inventory.json"):
            destination = results / Path(name).name
            shutil.copyfile(base / name, destination)
        shutil.copyfile(evidence / ".github/workflows/w10-recovery-check.yml", results / "workflow.yml")
        for row in request["trusted_checker_files"]:
            require(git(checker, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                    "trusted policy hash is not from the pinned commit: " + row["path"])
        before = [checked_file(checker, row["path"], row) for row in request["trusted_checker_files"]]
        write_json(results / "checker-before.json", before)
        inputs = []
        for row in request["inputs"]:
            inputs.append(checked_file(base, row["input_path"], row))
            archived = results / row["input_path"]
            archived.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / row["input_path"], archived)
            path = row["path"]
            require(path.startswith(("proofs/", "reductions/")) and path.endswith(".lean"), "unexpected staged path")
            existing = git(checker, "ls-tree", "HEAD", "--", path)
            actual_blob = existing.split()[2] if existing else None
            require(actual_blob == row["canonical_blob_at_pin"], "canonical source inventory changed: " + path)
            destination = checker / path
            if destination.exists():
                checked_file(checker, path, row)
            else:
                require(actual_blob is None or row["origin"] == "canonical", "unreviewed replacement")
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(base / row["input_path"], destination)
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
        with (formal / ".w10-check.lock").open("w") as lock:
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
            require("version 4.33.1" in version and "819816b2" in version, "unexpected Lean compiler identity")
            lint_rc = invoke(["python3", "-I", "tools/lint.py", request["expected_lint"]["file"], "data/catalog.json"],
                             checker, results, "lint", env, 60)
            require(lint_rc == 0, "official lint rejected the unchanged source")
            inspect_lint(read_json(results / "lint.stdout.log"), request["expected_lint"])
            rc = invoke(["bash", "tools/check.sh", request["expected_lint"]["file"], str(results / "verdict.json")],
                        checker, results, "official-check", env, 3150)
            # Never alter the checker, relax its environment, or rewrite its original verdict/logs.
            after = [checked_file(checker, row["path"], row) for row in request["trusted_checker_files"]]
            require(before == after, "trusted checker inputs changed during execution")
            write_json(results / "checker-after.json", after)
            staged = []
            for row in request["inputs"]:
                checked_file(base, row["input_path"], row)
                staged.append(checked_file(checker, row["path"], row))
                if row["path"].startswith("reductions/"):
                    module = "OMAReductions/R_" + re.sub(r"[^A-Za-z0-9]", "_", Path(row["path"]).stem) + ".lean"
                    checked_file(formal, module, row)
            write_json(results / "staged-inputs-after.json", staged)
            runtime_after = runtime_snapshot(formal, request)
            require(runtime_before == runtime_after, "runtime dependency identities changed")
            write_json(results / "runtime-after.json", runtime_after)
            verdict = read_json(results / "verdict.json")
            outcome["official_verdict"] = verdict.get("verdict")
            outcome["official_checker_exit_code"] = rc
            outcome["status"] = {"rejected": "checker_rejected", "fault": "checker_fault"}.get(
                verdict.get("verdict"), "infrastructure_fault")
            outcome["axioms"] = accepted_axioms(verdict, request["expected_lint"], rc)
            outcome["status"] = "accepted_independent_check"
            outcome["proof_sha256"] = PROOF_SHA256
            outcome["scope"] = "Exact recovered leaf with four archived R2 prerequisites; upstream registration and merge are separate."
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
