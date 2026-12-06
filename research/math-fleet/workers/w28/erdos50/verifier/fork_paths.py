"""Compare related public proof and reduction objects across the submission fork in one Git fetch."""
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
FORK = "https://github.com/tharunekam/open-math-agents.git"
ROOTS = ("mo-151173", "mo-259626", "Erdos50.erdos_50", "mo-146359", "opg-dividing-up-the-unrestricted-partitions", "oeis-a065026", "oeis-a085807", "oeis-a392775", "mo-207565", "oeis-a234308", "oeis-a237016", "oeis-a253176", "mo-376777", "arxiv-2208.02623", "mo-111827", "mo-319167", "mse-3336724", "oeis-a124161", "oeis-a151413", "mo-353694", "mo-435681", "mo-369917", "mo-500554", "mo-373013", "mo-70379", "mse-3099983", "mse-4564628", "mo-479419", "mo-348005", "mse-3450481", "mo-516909", "mo-429053", "oeis-a060394")


def git(repo, *args, seconds=180):
    return subprocess.check_output(["git", "-C", str(repo), *args], timeout=seconds)


def scan(repo):
    git(repo, "init", "--bare", "--quiet")
    git(repo, "-c", "protocol.version=2", "fetch", "--filter=blob:none", "--no-tags", "--depth=1",
        UPSTREAM, "refs/heads/main:refs/scan/upstream")
    git(repo, "-c", "protocol.version=2", "fetch", "--filter=blob:none", "--no-tags", "--depth=1",
        FORK, "+refs/heads/*:refs/scan/fork/*")
    refs = {}
    for line in git(repo, "for-each-ref", "--format=%(refname) %(objectname)", "refs/scan/fork").decode().splitlines():
        ref, commit = line.rsplit(" ", 1)
        refs[ref.removeprefix("refs/scan/fork/")] = commit
    if not refs:
        raise ValueError("Git returned no submission-fork branches")
    canonical = git(repo, "rev-parse", "refs/scan/upstream").decode().strip()
    tree_cache = {}
    root_cache = {}

    def related(tree_id):
        if tree_id not in tree_cache:
            found = {}
            for item in git(repo, "ls-tree", "-z", tree_id).split(b"\0"):
                if not item:
                    continue
                meta, name = item.split(b"\t", 1)
                stem = name.decode("utf-8", errors="replace").lower().removesuffix(".lean")
                if any(stem == target or stem.startswith(target + ".r") for target in ROOTS):
                    found[name.decode()] = meta.split()[2].decode()
            tree_cache[tree_id] = found
        return tree_cache[tree_id]

    def paths(commit):
        if commit not in root_cache:
            found = {}
            for item in git(repo, "ls-tree", "-z", commit, "--", "proofs", "reductions", "statements").split(b"\0"):
                if not item:
                    continue
                meta, dirname = item.split(b"\t", 1)
                directory = dirname.decode()
                for suffix, oid in related(meta.split()[2].decode()).items():
                    found[f"{directory}/{suffix}"] = oid
            root_cache[commit] = found
        return root_cache[commit]

    baseline = paths(canonical)
    changed = {}
    for ref, commit in refs.items():
        candidates = {name: oid for name, oid in paths(commit).items() if baseline.get(name) != oid}
        if candidates:
            changed[ref] = candidates
    return {"observed_at": datetime.now(timezone.utc).isoformat(), "canonical": canonical,
            "targets": ROOTS, "baseline": baseline, "fork_branches": refs, "heads_with_additional_or_different_objects": changed,
            "count": len(refs), "distinct_heads": len(set(refs.values())), "distinct_subtrees_read": len(tree_cache)}


def main():
    out = Path("site-results")
    out.mkdir(exist_ok=True)
    try:
        with TemporaryDirectory() as tmp:
            record = scan(Path(tmp))
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        record = {"error": str(error), "observed_at": datetime.now(timezone.utc).isoformat()}
    (out / "fork-paths.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in record.items() if k != "fork_branches"}))
    if "error" in record:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
