"""Bind an archived proof to the official checker at a specified upstream commit."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PACKET = Path("evidence/research/math-fleet/workers/w115/runs/r49-h2/official")
RESULTS = Path("results")
CHECKER = Path("checker")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).rstrip("\n")


def output(key, value):
    with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
        print(f"{key}={value}", file=stream)


def save(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def request():
    req = json.loads((PACKET / "request.json").read_bytes())
    for name in ("source_commit", "upstream_base", "submission_commit"):
        if name == "submission_commit" and name not in req:
            continue
        require(re.fullmatch("[0-9a-f]{40}", req[name]), f"Invalid {name}")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.'-]*", req["id"]), "Invalid catalog ID")
    require(re.fullmatch("[0-9a-f]{64}", req["proof_sha256"]), "Invalid proof digest")
    source = req["source_path"]
    require(re.fullmatch(r"[a-zA-Z0-9._/'-]+\.lean", source), "Invalid archive path")
    require(all(part not in {"", ".", ".."} for part in source.split("/")), "Invalid path component")
    require(git("evidence", "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "Wrong request commit")
    return req


def prepare(req):
    base = req["upstream_base"]
    expected = req.get("submission_commit", base)
    require(git(CHECKER, "rev-parse", "HEAD") == expected, "Wrong checker checkout")
    require(git("archive", "rev-parse", "HEAD") == req["source_commit"], "Wrong archive checkout")
    source = Path("archive") / req["source_path"]
    data = source.read_bytes()
    digest = sha256(data)
    require(digest == req["proof_sha256"], "Archive proof digest differs")
    source_blob = git("archive", "rev-parse", "HEAD:" + req["source_path"])
    require(git("archive", "hash-object", str(source.resolve())) == source_blob, "Archive bytes differ from Git")
    target = "proofs/" + req["id"] + ".lean"
    dest = CHECKER / target
    require(not git(CHECKER, "ls-tree", base, "--", target), "Proof already exists at the canonical base")
    require(not git(CHECKER, "status", "--porcelain=v1"), "Checker checkout has earlier edits")

    if "submission_commit" in req:
        git(CHECKER, "restore", "--ignore-skip-worktree-bits", "--source=HEAD", "--worktree", "--", target)
    else:
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(data)
        git(CHECKER, "add", "--sparse", "--", target)
        if "replay_commit" in req:
            raw_commit = req["replay_commit_raw"].encode("utf-8")
            require(len(raw_commit) < 2048 and re.fullmatch("[0-9a-f]{40}", req["replay_commit"]),
                    "Invalid clean commit metadata")
            tree = git(CHECKER, "write-tree")
            require(raw_commit.startswith(f"tree {tree}\nparent {base}\n".encode()),
                    "The staged proof and clean commit have different trees or parents")
            stored = subprocess.check_output(
                ["git", "-C", str(CHECKER), "hash-object", "-w", "-t", "commit", "--stdin"],
                input=raw_commit).decode().strip()
            require(stored == req["replay_commit"], "The staged commit differs from the checked branch")
            git(CHECKER, "update-ref", "HEAD", stored, base)
        else:
            git(CHECKER, "-c", "user.name=Lean verifier", "-c", "user.email=math-fleet@users.noreply.github.com",
                "commit", "-m", "Verify " + req["id"])

    clean_head = git(CHECKER, "rev-parse", "HEAD")
    require(git(CHECKER, "show", "-s", "--format=%P", clean_head) == base, "Wrong submission parent")
    diff = git(CHECKER, "diff", "--name-status", base, clean_head)
    require(diff == "A\t" + target, "The submission must add exactly the registered proof")
    require(dest.read_bytes() == data and git(CHECKER, "rev-parse", "HEAD:" + target) == source_blob,
            "Clean submission bytes differ from archived proof")
    subprocess.run(["python3", "-I", "tools/proof_checkout.py", target], cwd=CHECKER, check=True)
    catalog = json.loads((CHECKER / "data/catalog.json").read_bytes())
    formal_sha = catalog["meta"]["upstreamCommit"]
    require(re.fullmatch("[0-9a-f]{40}", formal_sha), "Invalid Formal Conjectures pin")
    require(not git(CHECKER, "status", "--porcelain=v1"), "Prerequisite restoration changed the submission")
    (RESULTS / "submitted.lean").write_bytes(data)
    save(RESULTS / "preparation.json", {
        "request": req, "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "research_sha": os.environ["GITHUB_SHA"], "proof_commit": clean_head,
        "proof_tree": git(CHECKER, "rev-parse", "HEAD^{tree}"), "diff": diff,
        "file": target, "bytes": len(data), "proof_blob": source_blob, "proof_sha256": digest,
        "formal_commit": formal_sha, "checker_blob": git(CHECKER, "rev-parse", "HEAD:tools/check.sh"),
        "linter_blob": git(CHECKER, "rev-parse", "HEAD:tools/lint.py"),
    })
    output("formal_commit", formal_sha)


def capture(name, argv, cwd):
    start = time.monotonic()
    with (RESULTS / (name + ".stdout")).open("wb") as out, (RESULTS / (name + ".stderr")).open("wb") as err:
        process = subprocess.run(argv, cwd=cwd, stdout=out, stderr=err, check=False)
    save(RESULTS / (name + "-command.json"), {
        "argv": argv, "cwd": str(cwd.resolve()), "exit_code": process.returncode,
        "elapsed_seconds": round(time.monotonic() - start, 3),
    })
    return process.returncode


def verify(req):
    meta = json.loads((RESULTS / "preparation.json").read_bytes())
    formal = Path("formal")
    require(git(formal, "rev-parse", "HEAD") == meta["formal_commit"], "Wrong formal checkout")
    manifest = json.loads((formal / "lake-manifest.json").read_bytes())
    package_revisions = {}
    for package in manifest["packages"]:
        actual = git(formal / ".lake/packages" / package["name"], "rev-parse", "HEAD")
        require(actual == package["rev"], "Package revision differs: " + package["name"])
        package_revisions[package["name"]] = actual
    meta.update(lean_version=(RESULTS / "lean-version.txt").read_text().strip(), packages=package_revisions)
    source = meta["file"]
    require(capture("lint", ["python3", "-I", "tools/lint.py", source, "data/catalog.json"], CHECKER) == 0,
            "The canonical linter rejected this file")
    lint = json.loads((RESULTS / "lint.stdout").read_bytes())
    verdict_path = (RESULTS / "verdict.json").resolve()
    rc = capture("checker", ["bash", "tools/check.sh", source, str(verdict_path)], CHECKER)
    raw = verdict_path.read_bytes() if verdict_path.is_file() else b""
    verdict = json.loads(raw) if raw else {}
    theorem = lint.get("theorem", "")
    log = verdict.get("log", "")
    allowed = False
    axioms = []
    if theorem in {"OMA.solution", "OMA.disproof"}:
        axiom_line = re.escape("'" + theorem + "'")
        audit_tail = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]+$", log)[-1]
        report = re.search(r"(?m)^" + axiom_line + r" depends on axioms: \[([^\]]*)\][ \t]*$", audit_tail)
        if report:
            axioms = [a.strip() for a in report[1].split(",") if a.strip()]
            allowed = set(axioms) <= ALLOWED
        else:
            allowed = bool(re.search(r"(?m)^" + axiom_line + r" does not depend on any axioms[ \t]*$", audit_tail))
    accepted = (rc == 0 and lint.get("ok") is True and verdict.get("verdict") == "accepted"
                and verdict.get("ok") is True and allowed and lint.get("file") == source
                and bool(lint.get("target")) and lint.get("problem") == req["id"]
                and all(verdict.get(k) == lint.get(k) for k in ("file", "problem", "target", "theorem"))
                and sha256((CHECKER / source).read_bytes()) == meta["proof_sha256"]
                and not git(CHECKER, "status", "--porcelain=v1"))
    meta.update(checker_exit=rc, official_verdict=verdict.get("verdict"), raw_verdict_sha256=sha256(raw),
                target=lint.get("target"), theorem=theorem, axioms=axioms,
                allowed_axioms=sorted(ALLOWED), accepted=accepted)
    save(RESULTS / "receipt.json", meta)
    require(accepted, "The command results and exact axiom audit did not establish acceptance")


def main():
    stage = sys.argv[1]
    req = request()
    if stage == "request":
        RESULTS.mkdir(exist_ok=True)
        shutil.copyfile(PACKET / "request.json", RESULTS / "request.json")
        for field in ("source_path", "source_commit"):
            output(field, req[field])
        has_submission = "submission_commit" in req
        output("submission_repository", ("tharunekam" if has_submission else "lefttosolve2") + "/open-math-agents")
        output("checkout_commit", req["submission_commit"] if has_submission else req["upstream_base"])
    elif stage == "prepare":
        prepare(req)
    elif stage == "verify":
        verify(req)
    else:
        raise ValueError("Unknown checker stage")


if __name__ == "__main__":
    main()
