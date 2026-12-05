"""Construct a reproducible upstream commit from the two verified signotope proofs."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

root = Path.cwd()
canonical = root / "canonical"
published = root / "published"
result = root / "result"
result.mkdir(exist_ok=True)
base = os.environ["CANONICAL"]
source = os.environ["PUBLISHED"]
case = os.environ["CASE"]
parent = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R1"
proofs = {
    "H2": ("76eab4863ed17db41464eaee67966d7e63dab161", "a841d54ba66beadc95a127dae164022915ef58d6ec7e612e662466a70dc9f2cf"),
    "H3": ("102fcd34c8861b0bc7c27b1b6376c81408c4070d", "e2db14665469e525a275ab216e59383da223c1c43da608ca10083676a45c7a27"),
}
ancestors = [
    ("Erdos107.erdos_107.R1", "450ebf77119b3a46635cdb3ba0c66bdd64a19157"),
    ("Erdos107.erdos_107.R1.H1.R1", "b629ceeeb32fd83794cc09c9fc7c662c962f6c58"),
    ("Erdos107.erdos_107.R1.H1.R1.H2.R1", "16c2bcc3ecd538d426874ee92389e00bd2869336"),
    ("Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2", "252ada231cda13a40f9313f309a64c73cf30280e"),
    ("Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1", "73aa12fefa3a9f933e135ddfc58cb5572068122e"),
    ("Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1", "aa6bad457969a779c0334a749eb4b8f7394064a9"),
    (parent, "ac812e125060b0d435adc58a647b3932644657a2"),
]

def git(repo, *args, data=None, env=None):
    return subprocess.run(["git", "-C", str(repo), *args], input=data, check=True,
                          stdout=subprocess.PIPE, env=env).stdout

def require(ok, message):
    if not ok:
        raise ValueError(message)

def oid(repo, revision):
    return git(repo, "rev-parse", revision).decode().strip()

require(oid(canonical, "HEAD") == base and oid(published, "HEAD") == source, "checkout revision")
proof_dir = canonical / "proofs"
proof_dir.mkdir(exist_ok=True)
ancestor_record = {}
for name, expected in ancestors:
    path = f"reductions/{name}.lean"
    actual = oid(canonical, f"{base}:{path}")
    require(actual == expected and git(canonical, "hash-object", path).decode().strip() == expected, path)
    ancestor_record[path] = expected
added = []
record = {}
for name, (blob, digest) in proofs.items():
    path = f"proofs/{parent}.{name}.lean"
    archived = "verification/oma-publication/" + path
    data = (published / archived).read_bytes()
    require(oid(published, f"{source}:{archived}") == blob and hashlib.sha256(data).hexdigest() == digest, path)
    old = git(canonical, "ls-tree", base, "--", path).decode().strip()
    if old:
        require(old.split()[2] == blob, f"A different proof already exists at {path}")
    else:
        added.append(path)
    (canonical / path).write_bytes(data)
    require(git(canonical, "hash-object", "-w", path).decode().strip() == blob, path)
    git(canonical, "update-index", "--add", "--cacheinfo", f"100644,{blob},{path}")
    record[path] = {"sha256": digest, "git_blob": blob, "already_in_base": bool(old)}
tree = git(canonical, "write-tree").decode().strip()
ref = "refs/heads/batch-erdos107-w136-w137-" + base[:8]
env = dict(os.environ, GIT_AUTHOR_NAME="github-actions[bot]", GIT_COMMITTER_NAME="github-actions[bot]",
           GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
           GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
           GIT_AUTHOR_DATE="2026-12-05T13:00:00Z", GIT_COMMITTER_DATE="2026-12-05T13:00:00Z")
head = base
if added:
    head = git(canonical, "commit-tree", tree, "-p", base, data=b"Erdos 107: verify two signotope cases\n", env=env).decode().strip()
    require(oid(canonical, head+"^") == base, "unexpected additional ancestry")
git(canonical, "update-ref", ref, head)
git(canonical, "symbolic-ref", "HEAD", ref)
diff = git(canonical, "diff-tree", "--no-commit-id", "--no-renames", "--name-status", "-r", base, head).decode().splitlines()
require(sorted(diff) == sorted("A\t"+path for path in added), "unexpected clean-branch changes")
require(oid(canonical, "HEAD^{tree}") == tree, "tree changed")
git(canonical, "diff", "--quiet")
git(canonical, "diff", "--cached", "--quiet", "HEAD")
if added and case == "H2":
    bundle = result / "clean-submission.bundle"
    git(canonical, "bundle", "create", str(bundle), ref, "^"+base)
    git(canonical, "bundle", "verify", str(bundle))
    (result/"bundle-heads.txt").write_bytes(git(canonical, "bundle", "list-heads", str(bundle)))
info = {"canonical": base, "publisher_commit": source, "clean_commit": head, "clean_tree": tree,
        "ref": ref, "changed_paths": diff, "proofs": record, "ancestors": ancestor_record}
(result/"clean-tree.json").write_text(json.dumps(info, indent=2)+"\n")
for name, path in {"checker": "tools/check.sh", "linter": "tools/lint.py", "catalog": "data/catalog.json"}.items():
    require(oid(canonical, f"{base}:{path}") == git(canonical, "hash-object", path).decode().strip(), name)
