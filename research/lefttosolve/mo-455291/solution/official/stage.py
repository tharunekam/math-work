#!/usr/bin/env python3
"""Bind the official checker checkout and stage exactly one proof and its prerequisite."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

CANONICAL = "c063d51d872ec4f4c64998fc5a2f96341a316090"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PROPOSAL = "1729a7ed1dfa3a11a4e0b24c3a992c80416f7036"
PROOF = "fb4966e993538eb4a535078b65373c607ce6613bb3f743c36bc31a7477162b8b"
STATEMENT = "027787d50423536108e11c6824bf0f0cc8b477ab15e4d072cea7336432b96349"
NAME = "mo-455291.lean"


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def stage(packet, repo, results):
    results.mkdir(parents=True, exist_ok=True)
    record = {
        "canonical_commit": git(repo, "rev-parse", "HEAD"),
        "statement_proposal": "https://github.com/lefttosolve2/open-math-agents/pull/182447",
        "statement_author": "grp06",
        "statement_proposal_commit": PROPOSAL,
        "canonical_sources": {},
        "checker_inputs": {},
    }

    def save(status, detail):
        record.update(status=status, detail=detail)
        (results / "stage.json").write_text(json.dumps(record, indent=2) + "\n")

    def stop(reason):
        save("stopped", reason)
        raise SystemExit(reason)

    save("inspecting", "Checking immutable canonical objects")
    if record["canonical_commit"] != CANONICAL:
        stop("Unexpected canonical commit")
    if git(repo, "status", "--porcelain", "--untracked-files=normal"):
        stop("Canonical checkout was already modified")
    for rel in ("data/catalog.json", "tools/check.sh", "tools/lint.py", "tools/oma_stage.lean",
                "tools/oma_audit.lean", "tools/proof_checkout.py"):
        path = repo / rel
        blob = git(repo, "rev-parse", f"HEAD:{rel}")
        if not path.is_file() or path.is_symlink() or git(repo, "hash-object", str(path.resolve())) != blob:
            stop(f"Checker input does not match the canonical Git blob: {rel}")
        record["checker_inputs"][rel] = {"git_blob": blob, "sha256": sha(path)}
        if rel.startswith("tools/"):
            archive = results / "trusted-checker" / rel
            archive.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, archive)
    catalog = json.loads((repo / "data/catalog.json").read_bytes())
    if catalog["meta"]["upstreamCommit"] != FORMAL:
        stop("Official catalog changed its formal-conjectures pin")
    for kind in ("statements", "proofs"):
        rel = f"{kind}/{NAME}"
        existing = git(repo, "ls-tree", "HEAD", "--", rel)
        info = {"exists": bool(existing)}
        if existing:
            mode, typ, blob = existing.split("\t")[0].split()
            path = repo / rel
            if mode != "100644" or typ != "blob" or not path.is_file() or path.is_symlink():
                stop(f"Unexpected canonical entry: {rel}")
            if git(repo, "hash-object", str(path.resolve())) != blob:
                stop(f"Canonical source differs from its Git blob: {rel}")
            info.update(git_blob=blob, sha256=sha(path))
        record["canonical_sources"][rel] = info
    ps = record["canonical_sources"][f"proofs/{NAME}"]
    ss = record["canonical_sources"][f"statements/{NAME}"]
    if ps["exists"]:
        stop("A canonical proof already exists; reconcile it before any submission")
    if ss["exists"] and ss["sha256"] != STATEMENT:
        stop("Canonical statement differs from the exact grp06 proposal")
    for kind, src, digest in (
        ("statements", packet / "SourceStatement.lean", STATEMENT),
        ("proofs", packet / "official/proofs" / NAME, PROOF),
    ):
        if sha(src) != digest:
            stop(f"Hash mismatch in prepared {kind} source")
    for kind, src in (("statements", packet / "SourceStatement.lean"),
                      ("proofs", packet / "official/proofs" / NAME)):
        dest = repo / kind / NAME
        if not record["canonical_sources"][f"{kind}/{NAME}"]["exists"]:
            dest.parent.mkdir(exist_ok=True)
            with dest.open("xb") as out, src.open("rb") as inp:
                shutil.copyfileobj(inp, out)
        archive = results / kind / NAME
        archive.parent.mkdir(exist_ok=True)
        shutil.copyfile(dest, archive)
        record[f"{kind}_checked_sha256"] = sha(archive)
    record["statement_staging"] = "existing canonical file" if ss["exists"] else "proposal used only in local check"
    save("ready", "Original official scripts, catalog, and hash-matched sources are ready")


if __name__ == "__main__":
    stage(*(Path(arg).resolve() for arg in sys.argv[1:]))
