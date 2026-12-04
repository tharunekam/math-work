"""Restore the already reviewed verification commit from its exact portable Git bundle."""
import hashlib
import json
import os
from pathlib import Path
import subprocess


WORKSPACE = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
PACKET = Path(__file__).resolve().parent
BASE = "7d709da61b9f54d236127fe217cfd46d6ebdb04f"
HEAD = "50f33fb458afcbaf238c6a88c3d10df9b6770a15"
BUNDLE_SHA256 = "37aeb3deaa08f9a2cf81a799302dd51559b56b84a180a6afe70980d8fdc88357"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def main():
    request = json.loads((PACKET / "request.json").read_text())
    bundle = PACKET / "wave2-verification.bundle"
    if hashlib.sha256(bundle.read_bytes()).hexdigest() != BUNDLE_SHA256:
        raise ValueError("Portable verification bundle digest differs")
    if request["checker_commit"] != BASE or request["clean_head"] != HEAD:
        raise ValueError("Request selects another canonical or verification commit")
    checker = WORKSPACE / "checker"
    if git(checker, "rev-parse", "HEAD") != BASE:
        raise ValueError("The canonical checkout differs")
    submission = WORKSPACE / "submission"
    if submission.exists():
        raise ValueError("Submission directory must be new")
    subprocess.run(["git", "init", "--quiet", str(submission)], check=True)
    object_dir = git(checker, "rev-parse", "--path-format=absolute", "--git-path", "objects")
    (submission / ".git/objects/info/alternates").write_text(object_dir + "\n")
    (submission / ".git/shallow").write_text(BASE + "\n")
    git(submission, "update-ref", "refs/heads/canonical-base", BASE)
    git(submission, "bundle", "verify", str(bundle))
    git(submission, "fetch", "--no-tags", str(bundle), "refs/heads/w42-wave2-portable-verification")
    if git(submission, "rev-parse", "FETCH_HEAD") != HEAD:
        raise ValueError("Bundle contains another verification commit")
    rows = request["accepted_prerequisites"] + request["reductions"] + request["proofs"]
    if len(rows) != 26 or len({r["path"] for r in rows}) != 26:
        raise ValueError("Expected exactly 26 unique verification inputs")
    git(submission, "config", "core.sparseCheckout", "true")
    git(submission, "config", "core.sparseCheckoutCone", "false")
    (submission / ".git/info/sparse-checkout").write_text("".join("/" + r["path"] + "\n" for r in rows))
    git(submission, "checkout", "--quiet", "--detach", "--force", HEAD)
    if git(submission, "rev-list", "--parents", "-1", "HEAD").split() != [HEAD, BASE]:
        raise ValueError("Verification commit parent differs")
    if git(submission, "rev-parse", "HEAD^{tree}") != request["clean_tree"]:
        raise ValueError("Verification tree differs")
    for row in rows:
        raw = (submission / row["path"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if (len(raw) != row["bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]
                or blob != row["git_blob"]):
            raise ValueError("Restored input differs: " + row["path"])
    if git(submission, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("Restored verification checkout is dirty")
    print(json.dumps({"restored_commit": HEAD, "parent": BASE, "tree": request["clean_tree"],
                      "bundle_sha256": BUNDLE_SHA256, "verified_sources": len(rows)}), flush=True)


if __name__ == "__main__":
    main()
