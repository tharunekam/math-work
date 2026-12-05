"""Prepare the ten-file clean checker after the exact H4 parent is on canonical main."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import tempfile

from assemble_children import assemble, git, HERE, MANIFEST, UPSTREAM

sys.path.insert(0, str(HERE.parent / "split"))
from clean_fork_check import build


def render_workflow(meta):
    base, head, tree, digest = (meta[key] for key in ("base", "head", "tree", "pack_sha256"))
    if not re.fullmatch("[0-9a-f]{40}", tree) or not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("invalid submission tree or pack binding")
    workflow = build("children", base, head)
    begin = workflow.index("      - name: Read the immutable clean submission")
    end = workflow.index("      - name: Obtain the canonical checker", begin)
    checkout = workflow[begin:end].replace("repository: tharunekam/open-math-agents",
                                           "repository: lefttosolve2/open-math-agents")
    checkout = checkout.replace("ref: ${{ env.FORK_HEAD }}", "ref: ${{ env.CANONICAL }}")
    patterns = [line.strip() for line in checkout.splitlines() if line.strip().startswith("/")]
    expected = ["/" + row["path"] for row in MANIFEST["paths"]]
    if len(patterns) != 10 or set(patterns) != set(expected):
        raise ValueError("sparse candidate checkout does not materialize all ten submission files")
    workflow = workflow[:begin] + checkout + workflow[end:]
    evidence = "            research/lefttosolve/oeis-a271648/checker"
    workflow = workflow.replace(evidence, "            research/math-fleet/workers/w129/publication\n" + evidence)
    marker = '          test "$(git -C candidate rev-parse HEAD)" = "$FORK_HEAD"'
    if workflow.count(marker) != 1:
        raise ValueError("unexpected clean-checker template")
    block = f"""          pack=evidence/research/math-fleet/workers/w129/publication/phase2.pack
          printf '%s  %s\\n' {digest} "$pack" | sha256sum --check
          test "$(git -C candidate rev-parse HEAD)" = "$CANONICAL"
          git -C candidate index-pack --stdin < "$pack"
          test "$(git -C candidate rev-parse "$FORK_HEAD^{{tree}}")" = {tree}
          git -C candidate switch -c batch/w129-erdos107-h4-eight-cases-{base[:8]} "$FORK_HEAD"
          printf '%s\\n' {tree} > result/submission-tree.txt
          printf '%s\\n' {digest} > result/submission-pack-sha256.txt
"""
    return workflow.replace(marker, block + marker)


def prepare(repo, worker, base, output):
    tree = assemble(repo, worker, base)
    head = git(repo, "commit-tree", tree, "-p", base, "-m",
               "Prove all eight sign cases in the 16-point Erdos 107 H4 reduction").decode().strip()
    paths = [row["path"] for row in MANIFEST["paths"]]
    objects = [head, tree]
    for path in ["reductions", "proofs", *paths]:
        objects.append(git(repo, "rev-parse", head + ":" + path).decode().strip())
    # An explicit closed list of new objects avoids delta references to uncached canonical blobs.
    pack = git(repo, "pack-objects", "--quiet", "--stdout", "--window=0",
               data=("\n".join(objects) + "\n").encode())
    digest = sha256(pack).hexdigest()
    meta = {"base": base, "head": head, "tree": tree, "pack_sha256": digest, "pack_bytes": len(pack),
            "proof_files": len(paths), "changed_paths": paths}
    # Independently restore the addition in a bare repository without remotes or alternates.
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        empty = Path(tmp)
        git(empty, "init", "--bare", "--quiet")
        for rev in (base, base + "^{tree}", base + ":proofs", base + ":reductions"):
            oid = git(repo, "rev-parse", rev).decode().strip()
            kind = git(repo, "cat-file", "-t", oid).decode().strip()
            actual = git(empty, "hash-object", "-t", kind, "-w", "--stdin", data=git(repo, "cat-file", kind, oid))
            if actual.decode().strip() != oid:
                raise ValueError("base object failed its independent hash check")
        git(empty, "index-pack", "--stdin", data=pack)
        diff = git(empty, "diff", "--no-renames", "--name-status", base, head).decode().splitlines()
        if sorted(diff) != sorted("A\t" + path for path in paths):
            raise ValueError("the rehydrated Git commit differs from the ten reviewed additions")
        if git(empty, "show", "-s", "--format=%P %T", head).decode().strip() != f"{base} {tree}":
            raise ValueError("restored parent or tree differs")
        for row in MANIFEST["paths"]:
            if sha256(git(empty, "show", head + ":" + row["path"])).hexdigest() != row["sha256"]:
                raise ValueError("restored checker input differs: " + row["path"])
    workflow = render_workflow(meta)
    (output / "phase2.pack").write_bytes(pack)
    (output / "clean-children.yml").write_text(workflow)
    (output / "children-git-binding.json").write_text(json.dumps(meta, indent=2) + "\n")
    return meta


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream_repository", type=Path)
    parser.add_argument("worker_repository", type=Path)
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()
    repo = args.upstream_repository
    rows = git(repo, "ls-remote", "--exit-code", UPSTREAM, "refs/heads/main").decode().splitlines()
    if len(rows) != 1 or rows[0].split()[1] != "refs/heads/main":
        raise ValueError("could not identify canonical main")
    base = rows[0].split()[0]
    git(repo, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--depth=1",
        "--filter=blob:none", UPSTREAM, base)
    args.output_directory.mkdir(parents=True, exist_ok=True)
    meta = prepare(repo, args.worker_repository, base, args.output_directory)
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
