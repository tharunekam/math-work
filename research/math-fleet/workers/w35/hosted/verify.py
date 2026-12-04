#!/usr/bin/env python3
"""Verify one immutable w35 proof packet with the unchanged pinned OMA checker."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import time

CHECKER = "63f27075cfded77d0dadcdac59b3e8782c48f667"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
WORKER = "research/math-fleet/workers/w35/"
TRUSTED = (
    "tools/check.sh", "tools/lint.py", "tools/oma_stage.lean", "tools/oma_audit.lean",
    "tools/proof_checkout.py", "tools/large_proofs.txt", "data/catalog.json",
    "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IDENTITY = ("file", "type", "problem", "theorem", "target", "imports", "prerequisite")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def safe_file(root, relative):
    path = Path(relative)
    require(not path.is_absolute() and path.parts and ".." not in path.parts, "unsafe relative path")
    out = root / path
    require(out.is_file() and not out.is_symlink() and out.resolve().is_relative_to(root),
            "missing regular file or path outside checkout: " + relative)
    return out


def file_record(path, name):
    data = path.read_bytes()
    return {"path": name, "bytes": len(data), "sha256": sha256(data), "git_blob": blob(data)}


def canonical_record(checker, relative):
    path = safe_file(checker, relative)
    record = file_record(path, relative)
    require(record["git_blob"] == git(checker, "rev-parse", "HEAD:" + relative),
            "working file differs from pinned Git blob: " + relative)
    return record


def validate_manifest(manifest):
    require(manifest.get("schema_version") == 1, "unsupported packet schema")
    proof = manifest["proof"]
    match = re.fullmatch(r"proofs/([A-Za-z0-9_.'-]+)\.lean", proof["path"])
    require(match is not None, "invalid exact proof path")
    require(proof["source"].startswith(WORKER), "candidate must be inside w35")
    require(re.fullmatch(r"[0-9a-f]{64}", proof["sha256"]) is not None, "invalid proof SHA-256")
    expected = manifest["expected_lint"]
    require(all(key in expected for key in IDENTITY), "incomplete expected lint identity")
    require(expected["file"] == proof["path"] and expected["problem"] == match[1]
            and expected["type"] in ("proof", "step"), "packet does not name its exact proof target")
    require(expected["theorem"] in {"OMA.solution", "OMA.disproof"}, "unexpected theorem")
    require(not any(expected.get(k) for k in ("skipAxiomsOf", "placeholders", "hypotheses")),
            "this driver supports proofs/disproofs without placeholder-axiom exemptions")
    return proof, expected


def check_identity(verdict, expected):
    require(verdict.get("ok") is True and verdict.get("errors") == [], "official lint rejected source")
    for key in IDENTITY:
        require(verdict.get(key) == expected[key], "official lint identity differs: " + key)
    for key in ("skipAxiomsOf", "placeholders", "hypotheses"):
        require(not verdict.get(key), "unexpected axiom exemption or reduction hypotheses")


def accepted_axioms(verdict, expected, returncode):
    check_identity(verdict, expected)
    require(returncode == 0 and verdict.get("verdict") == "accepted", "official checker did not accept")
    require(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            "unexpected acceptance reason")
    log = verdict.get("log", "")
    marks = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log))
    require(bool(marks), "missing final audit marker")
    audit = log[marks[-1].end():].strip()
    name = re.escape("'" + expected["theorem"] + "'")
    reports = re.findall(name + r" (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", audit)
    require(len(reports) == 1, "ambiguous or missing final theorem axiom report")
    if reports[0].endswith("does not depend on any axioms"):
        return []
    axioms = {a.strip() for a in reports[0].split("[", 1)[1][:-1].split(",") if a.strip()}
    require(axioms <= ALLOWED, "forbidden transitive axioms: " + ", ".join(sorted(axioms - ALLOWED)))
    return sorted(axioms)


def invoke(command, cwd, results, label, env, timeout):
    started = time.monotonic()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
        try:
            code, expired = proc.wait(timeout=timeout), False
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            code, expired = 124, True
    write_json(results / (label + ".invocation.json"), {"argv": command, "cwd": str(cwd),
        "exit_code": code, "timed_out": expired, "elapsed_seconds": round(time.monotonic() - started, 3)})
    return code


def runtime_snapshot(formal):
    require(git(formal, "rev-parse", "HEAD") == FORMAL, "wrong Formal Conjectures commit")
    require((formal / "lean-toolchain").read_text().strip() == TOOLCHAIN, "wrong Lean toolchain")
    raw = (formal / "lake-manifest.json").read_bytes()
    require(sha256(raw) == MANIFEST_SHA256, "dependency manifest changed")
    packages = {}
    for package in json.loads(raw)["packages"]:
        name, revision = package["name"], package["rev"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name) is not None, "invalid package name")
        root = formal / ".lake/packages" / name
        require(git(root, "rev-parse", "HEAD") == revision, "wrong dependency revision: " + name)
        require(not git(root, "diff", "--name-only", "HEAD", "--"), "modified dependency: " + name)
        packages[name] = revision
    changed = set(git(formal, "diff", "--name-only", "HEAD", "--").splitlines())
    require(changed <= {"lakefile.toml"}, "unexpected tracked runtime modification")
    return {"formal_commit": FORMAL, "manifest_sha256": sha256(raw), "packages": packages}


def archive_staged_modules(checker, formal, results):
    mapping = {}
    for source in git(checker, "ls-tree", "-r", "--name-only", "HEAD", "--", "statements", "reductions").splitlines():
        if not source.endswith(".lean"):
            continue
        folder, prefix = ("OMAStatements", "S_") if source.startswith("statements/") else ("OMAReductions", "R_")
        module = folder + "/" + prefix + re.sub(r"[^A-Za-z0-9]", "_", Path(source).stem) + ".lean"
        mapping.setdefault(module, []).append(source)
    rows = []
    for folder in ("OMAStatements", "OMAReductions"):
        for path in sorted((formal / folder).glob("*.lean")):
            module = path.relative_to(formal).as_posix()
            sources = mapping.get(module, [])
            require(len(sources) == 1, "missing or ambiguous canonical module: " + module)
            record = file_record(path, sources[0])
            require(record["git_blob"] == git(checker, "rev-parse", "HEAD:" + sources[0]),
                    "staged module differs from canonical source: " + module)
            destination = results / "canonical-sources" / sources[0]
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, destination)
            rows.append(record)
    write_json(results / "staged-canonical-inputs.json", rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--manifest", default=WORKER + "hosted/packet.json")
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=True)
    outcome = {"official_checked": False, "upstream_merged": False, "status": "infrastructure_fault",
               "checker_commit": CHECKER, "formal_commit": FORMAL,
               "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        manifest_path = safe_file(evidence, args.manifest)
        manifest = read_json(manifest_path)
        proof, expected = validate_manifest(manifest)
        outcome.update(proof_path=proof["path"], proof_sha256=proof["sha256"], target_id=expected["problem"])
        outcome["evidence_commit"] = git(evidence, "rev-parse", "HEAD")
        require(not os.environ.get("GITHUB_SHA") or outcome["evidence_commit"] == os.environ["GITHUB_SHA"],
                "evidence differs from workflow commit")
        require(git(checker, "rev-parse", "HEAD") == CHECKER, "wrong canonical checker commit")
        canonical_record(evidence, args.manifest)
        require(git(formal, "rev-parse", "HEAD") == FORMAL, "wrong formal checkout")
        require(not git(formal, "diff", "--name-only", "HEAD", "--"), "formal checkout starts modified")
        require(read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] == FORMAL,
                "checker requires a different runtime")
        require(not git(checker, "ls-tree", "HEAD", "--", proof["path"]), "target already proved at checker pin")
        trusted_before = [canonical_record(checker, p) for p in TRUSTED]
        write_json(results / "trusted-before.json", trusted_before)
        source = safe_file(evidence, proof["source"])
        canonical_record(evidence, proof["source"])
        candidate = file_record(source, proof["path"])
        require(candidate["sha256"] == proof["sha256"] and candidate["bytes"] <= 524288,
                "candidate hash or size mismatch")
        write_json(results / "candidate-identity.json", candidate)
        shutil.copyfile(source, results / "candidate.lean")
        shutil.copyfile(manifest_path, results / "packet.json")
        shutil.copyfile(Path(__file__).resolve(), results / "verify.py")
        workflow = safe_file(evidence, ".github/workflows/math-fleet-w35-check.yml")
        shutil.copyfile(workflow, results / "workflow.yml")
        # The unchanged helper's CLI defaults to HEAD^1. A pinned check MUST use HEAD.
        previous_cwd = Path.cwd()
        try:
            os.chdir(checker)
            helper = runpy.run_path(str(checker / "tools/proof_checkout.py"))
            prerequisites = helper["lint_prerequisites"](proof["path"])
            helper["restore"](prerequisites, "HEAD")
        finally:
            os.chdir(previous_cwd)
        restored = [canonical_record(checker, p) for p in prerequisites if (checker / p).is_file()]
        write_json(results / "restored-prerequisites.json", {"revision": "HEAD", "commit": CHECKER, "files": restored})
        destination = checker / proof["path"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        env = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and k not in {"GIT_ASKPASS", "SSH_ASKPASS", "PYTHONPATH", "PYTHONHOME", "LEAN_PATH", "LEAN_SRC_PATH"}}
        env.update(OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1")
        write_json(results / "checker-environment.json", {"OMA_FC": str(formal), "OMA_CHECK_GIT_SOURCE": "1"})
        require(sha256((formal / "lake-manifest.json").read_bytes()) == MANIFEST_SHA256, "wrong pre-cache manifest")
        require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0, "cache setup failed")
        runtime_before = runtime_snapshot(formal)
        write_json(results / "runtime-before.json", runtime_before)
        require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
        version = (results / "lean-version.stdout.log").read_text()
        require("version 4.33.1," in version and COMPILER[:8] in version, "wrong compiler identity")
        require(invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0, "Lean location failed")
        compiler = Path((results / "lean-location.stdout.log").read_text().strip())
        write_json(results / "compiler.json", {"version": version.strip(), "sha256": sha256(compiler.read_bytes())})
        lint_rc = invoke(["python3", "-I", "tools/lint.py", proof["path"], "data/catalog.json"], checker, results, "lint", env, 90)
        require(lint_rc == 0, "official lint failed")
        check_identity(read_json(results / "lint.stdout.log"), expected)
        rc = invoke(["bash", "tools/check.sh", proof["path"], str(results / "verdict.json")], checker, results, "official-check", env, 3150)
        outcome["official_checker_exit_code"] = rc
        verdict = read_json(results / "verdict.json")
        outcome["official_verdict"] = verdict.get("verdict")
        outcome["verdict_sha256"] = sha256((results / "verdict.json").read_bytes())
        outcome["status"] = {"rejected": "checker_rejected", "fault": "checker_fault"}.get(verdict.get("verdict"), "infrastructure_fault")
        require(file_record(destination, proof["path"]) == candidate, "proof changed during checking")
        require(file_record(source, proof["path"]) == candidate, "evidence candidate changed")
        require(git(checker, "rev-parse", "HEAD") == CHECKER, "checker revision changed during checking")
        trusted_after = [canonical_record(checker, p) for p in TRUSTED]
        require(trusted_after == trusted_before, "trusted inputs changed during checking")
        write_json(results / "trusted-after.json", trusted_after)
        runtime_after = runtime_snapshot(formal)
        require(runtime_after == runtime_before, "runtime identities changed during checking")
        write_json(results / "runtime-after.json", runtime_after)
        archive_staged_modules(checker, formal, results)
        (results / "formal-lakefile.diff").write_text(git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
        outcome["axioms"] = accepted_axioms(verdict, expected, rc)
        outcome.update(status="official_checked", official_checked=True)
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        outcome["recorded_at"] = datetime.now(timezone.utc).isoformat()
        write_json(results / "result.json", outcome)
        rows = [sha256(p.read_bytes()) + "  " + p.relative_to(results).as_posix()
                for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(rows) + "\n")
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["official_checked"] else 1


if __name__ == "__main__":
    sys.exit(main())
