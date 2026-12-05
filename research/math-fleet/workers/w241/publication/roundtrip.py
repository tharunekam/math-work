"""Recover the exact five-file submission in a fresh repository from four upstream objects."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def git(repo, *args, data=None):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", repo, *args], input=data)


def verify(upstream, packet=HERE):
    meta = json.loads((packet / "clean.json").read_bytes())
    data = (packet / "submission.pack").read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if len(data) != meta["pack_bytes"] or digest != meta["pack_sha256"]:
        raise ValueError("pack differs from recorded digest or size")
    base, head = meta["base"], meta["head"]
    with tempfile.TemporaryDirectory() as work:
        repo = Path(work) / "bare"
        subprocess.run(["git", "init", "-q", "--bare", repo], check=True)
        base_objects = []
        specs = [("commit", base), ("tree", base + "^{tree}"),
                 ("tree", base + ":proofs"), ("tree", base + ":reductions")]
        for kind, revision in specs:
            oid = git(upstream, "rev-parse", revision).decode().strip()
            raw = git(upstream, "cat-file", kind, oid)
            copied = git(repo, "hash-object", "-w", "-t", kind, "--stdin", data=raw).decode().strip()
            if copied != oid:
                raise ValueError("base Git object differs: " + revision)
            base_objects.append(oid)
        git(repo, "index-pack", "--stdin", "--fix-thin", data=data)
        if git(repo, "rev-parse", head + "^{tree}").decode().strip() != meta["tree"]:
            raise ValueError("different clean tree")
        headers = git(repo, "cat-file", "commit", head).split(b"\n\n", 1)[0].splitlines()
        if [h[7:].decode() for h in headers if h.startswith(b"parent ")] != [base]:
            raise ValueError("different clean parent")
        changes = git(repo, "diff", "--name-status", "--no-renames", base, head).decode().splitlines()
        if sorted(changes) != sorted("A\t" + p for p in meta["files"]):
            raise ValueError("clean diff differs from the five paths")
        for path, row in meta["files"].items():
            raw = git(repo, "show", head + ":" + path)
            oid = git(repo, "rev-parse", head + ":" + path).decode().strip()
            if oid != row["blob"] or len(raw) != row["bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]:
                raise ValueError("clean file differs: " + path)
    return {"base_objects": base_objects, "head": head, "tree": meta["tree"], "files": len(changes),
            "pack_sha256": digest, "pack_bytes": len(data), "roundtrip": True}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--packet", type=Path, default=HERE)
    args = parser.parse_args()
    result = verify(args.upstream, args.packet)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(result)
