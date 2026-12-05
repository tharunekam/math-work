"""Build the exact ten-file follow-up on the canonical commit containing the first reduction."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
MANIFEST = json.loads((HERE / "dependent-batch.json").read_text())
WORKER = "research/math-fleet/workers/w129"


def git(repo, *args, data=None):
    return subprocess.check_output(["git", "-C", repo, *args], input=data)


def contents(repo, revision, path):
    return git(repo, "show", f"{revision}:{path}")


def add_to_tree(repo, tree, additions):
    entries = {}
    for entry in git(repo, "ls-tree", "-z", tree).split(b"\0"):
        if entry:
            info, name = entry.split(b"\t", 1)
            entries[name] = info
    for name, (mode, oid, replace) in additions.items():
        name = name.encode()
        if (name in entries) != replace:
            raise ValueError("unexpected existing tree entry: " + name.decode())
        entries[name] = f"{mode} {oid}".encode()
    serialized = b"".join(info + b"\t" + name + b"\0" for name, info in entries.items())
    return git(repo, "mktree", "-z", "--missing", data=serialized).decode().strip()


def assemble(repo, worker_repo, base):
    prerequisite = MANIFEST["submit_after"]
    present = git(repo, "ls-tree", base, "--", prerequisite["path"]).split()
    if len(present) != 4 or present[2].decode() != prerequisite["git_blob"]:
        raise ValueError("the required previously checked parent reduction is absent or differs")
    if sha256(contents(repo, base, prerequisite["path"])).hexdigest() != prerequisite["sha256"]:
        raise ValueError("parent reduction source digest differs")
    rev = MANIFEST["verification_commit"]
    receipt = json.loads(contents(worker_repo, rev, WORKER + "/checker/complete-assembly.json"))
    assembly = contents(worker_repo, rev, WORKER + "/split/EightCaseAssembly.lean")
    if (receipt["distributed_case_proof_accepted"] is not True
            or receipt["assembly_sha256"] != MANIFEST["complete_assembly"]
            or sha256(assembly).hexdigest() != receipt["assembly_sha256"]):
        raise ValueError("complete case assembly differs from the checked proof")
    dirs = {"proofs": {}, "reductions": {}}
    for row in MANIFEST["paths"]:
        path = Path(row["path"])
        if (len(path.parts) != 2 or path.parts[0] not in dirs or path.suffix != ".lean"
                or row["verified_source"] != f"{WORKER}/split/ready/{path.as_posix()}"):
            raise ValueError("unexpected submission path")
        src = contents(worker_repo, rev, row["verified_source"])
        result = receipt["verdicts"][row["path"]]
        if sha256(src).hexdigest() != row["sha256"] or result["source_sha256"] != row["sha256"]:
            raise ValueError("source digest differs: " + str(path))
        blob = git(repo, "hash-object", "-w", "--stdin", data=src).decode().strip()
        group = dirs[path.parts[0]]
        if path.name in group:
            raise ValueError("duplicate submission path")
        group[path.name] = ("100644 blob", blob, False)
    if [len(dirs[d]) for d in ("proofs", "reductions")] != [8, 2]:
        raise ValueError("expected both reductions and all eight leaves")
    changed = {}
    for folder, files in dirs.items():
        old = git(repo, "rev-parse", f"{base}:{folder}").decode().strip()
        changed[folder] = ("040000 tree", add_to_tree(repo, old, files), True)
    tree = add_to_tree(repo, base, changed)
    diff = git(repo, "diff", "--no-renames", "--name-status", base, tree).decode().splitlines()
    if sorted(diff) != sorted("A\t" + r["path"] for r in MANIFEST["paths"]):
        raise ValueError("submission diff differs from the verified ten files")
    return tree


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("upstream_clone", type=Path)
    p.add_argument("worker_clone", type=Path)
    a = p.parse_args()
    refs = git(a.upstream_clone, "ls-remote", "--exit-code", UPSTREAM, "refs/heads/main").splitlines()
    if len(refs) != 1 or refs[0].split()[1] != b"refs/heads/main":
        raise ValueError("canonical main was not uniquely identified")
    base = refs[0].split()[0].decode()
    git(a.upstream_clone, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--depth=1",
        "--filter=blob:none", UPSTREAM, base)
    tree = assemble(a.upstream_clone, a.worker_clone, base)
    commit = git(a.upstream_clone, "commit-tree", tree, "-p", base, "-m",
                 "Prove all eight sign cases in the 16-point Erdős 107 H4 reduction").decode().strip()
    print(json.dumps({"canonical_base": base, "clean_tree": tree, "clean_commit": commit,
                      "verified_files": len(MANIFEST["paths"])}, indent=2))


if __name__ == "__main__":
    main()
