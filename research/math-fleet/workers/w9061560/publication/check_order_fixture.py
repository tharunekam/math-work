"""Exercise the two publication stages using only immutable proof and tree bytes."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from prepare_intake import PARENT, paths_for_phase, require


def replace_entry(repo, tree, name, kind, sha):
    def git(*args, data=None):
        return subprocess.check_output(["git", "-C", str(repo), *args], input=data,
                                       env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
    rows = {}
    for row in git("ls-tree", "-z", tree).split(b"\0"):
        if row:
            header, key = row.split(b"\t", 1)
            rows[key] = header
    rows[name.encode()] = (("040000" if kind == "tree" else "100644") + " " + kind + " " + sha).encode()
    entries = []
    for key, header in rows.items():
        mode, obj_kind, oid = header.split()
        order = key + (b"/" if obj_kind == b"tree" else b"")
        entry = mode.lstrip(b"0") + b" " + key + b"\0" + bytes.fromhex(oid.decode())
        entries.append((order, entry))
    encoded = b"".join(entry for _, entry in sorted(entries))
    return git("hash-object", "-w", "-t", "tree", "--stdin", data=encoded).decode().strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("binding", type=Path)
    args = parser.parse_args()
    binding = json.loads(args.binding.read_bytes())
    repo = args.repo
    base, fork = binding["base"], binding["head"]
    target = binding["problem"]
    reduction = f"reductions/{target}.R1.lean"
    name = Path(reduction).name
    checked = binding["files"][reduction]["git_blob"]
    require(len(paths_for_phase(repo, base, binding, "reduction")) == 1, "actual initial parent missing")
    require(paths_for_phase(repo, fork, binding, "leaves") == [], "existing canonical leaf proposed twice")
    def add_parent(blob):
        subtree = replace_entry(repo, base + ":reductions", name, "blob", blob)
        return replace_entry(repo, base, "reductions", "tree", subtree)
    for tree in (base, add_parent(PARENT)):
        try:
            paths_for_phase(repo, tree, binding, "leaves")
        except ValueError as error:
            require(str(error).startswith("required checked reduction"), "unrelated fixture failure")
        else:
            raise AssertionError("premature or unrelated parent admitted")
    ready_tree = add_parent(checked)
    leaves = paths_for_phase(repo, ready_tree, binding, "leaves")
    require(len(leaves) == 4 and all(p == reduction and b == checked for _, p, b in leaves),
            "identical landed parent did not unlock exactly four leaves")
    print(json.dumps(dict(actual_base=base, actual_fork=fork, actual_parent=PARENT,
                          checked_child_parent=checked, parent_only_test_tree=ready_tree,
                          rejected_missing_parent=True, rejected_wrong_parent=True,
                          excludes_existing_leaves=4, selects_after_exact_parent=[p for p, _, _ in leaves]),
                     indent=2))


if __name__ == "__main__":
    main()
