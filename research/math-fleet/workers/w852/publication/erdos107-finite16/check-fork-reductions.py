"""Find any proof or numbered reduction for the exact H2 at every fork head."""
import datetime as dt
import json
from pathlib import Path
import re
import subprocess
import sys

TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2"
PROOF = TARGET + ".lean"
REDUCTION = re.compile(re.escape(TARGET) + r"\.R[0-9]+\.lean")
FORK = "https://github.com/tharunekam/open-math-agents.git"
CANONICAL = "https://github.com/lefttosolve2/open-math-agents.git"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True)


def main(directory):
    out = Path(directory).resolve()
    out.mkdir(parents=True, exist_ok=True)
    repo = out.parent / "fork-object-census.git"
    subprocess.run(["git", "init", "--bare", str(repo)], check=True)
    git(repo, "remote", "add", "origin", FORK)
    git(repo, "remote", "add", "canonical", CANONICAL)
    git(repo, "-c", "http.version=HTTP/1.1", "fetch", "--no-tags", "--filter=blob:none", "--depth=1",
        "origin", "+refs/heads/*:refs/remotes/fork/*")
    git(repo, "-c", "http.version=HTTP/1.1", "fetch", "--no-tags", "--filter=blob:none", "--depth=1",
        "canonical", "+refs/heads/main:refs/remotes/canonical/main")
    refs = {}
    for line in git(repo, "for-each-ref", "--format=%(objectname) %(refname)", "refs/remotes/fork").splitlines():
        sha, ref = line.split(" ", 1)
        refs[ref.removeprefix("refs/remotes/fork/")] = sha
    main_sha = git(repo, "rev-parse", "refs/remotes/canonical/main").strip()
    if not refs or "main" not in refs:
        raise ValueError("Fork enumeration did not include main")
    by_tree = {}
    by_tip = {}
    for commit in set(refs.values()) | {main_sha}:
        hits = []
        for name in ("proofs", "reductions"):
            tree_line = git(repo, "ls-tree", commit, "--", name).strip()
            if not tree_line:
                continue
            mode, kind, sha = tree_line.split("\t", 1)[0].split()
            if kind != "tree":
                raise ValueError(f"{commit}:{name} is not a directory")
            key = (name, sha)
            if key not in by_tree:
                found = []
                for row in git(repo, "ls-tree", sha).splitlines():
                    metadata, file = row.split("\t", 1)
                    if (name == "proofs" and file == PROOF) or (name == "reductions" and REDUCTION.fullmatch(file)):
                        found.append({"path": f"{name}/{file}", "blob": metadata.split()[2]})
                by_tree[key] = found
            hits.extend(by_tree[key])
        by_tip[commit] = hits
    live = {}
    for line in git(repo, "ls-remote", "--heads", "origin").splitlines():
        sha, ref = line.split()
        live[ref.removeprefix("refs/heads/")] = sha
    changed = {n: {"fetched": refs.get(n), "live": live.get(n)} for n in sorted(refs.keys() | live.keys())
               if refs.get(n) != live.get(n)}
    report = {"observed_utc": dt.datetime.now(dt.UTC).isoformat(), "target": TARGET,
              "canonical": main_sha, "canonical_hits": by_tip[main_sha], "fork_refs": refs,
              "fork_matches": {name: by_tip[sha] for name, sha in refs.items() if by_tip[sha]},
              "distinct_tips": len(set(refs.values())), "inspected_directory_trees": len(by_tree),
              "heads_changed_after_fetch": changed}
    (out / "fork.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({**{k:v for k,v in report.items() if k!="fork_refs"}, "fork_ref_count":len(refs)}, indent=2))


if __name__ == "__main__":
    main(sys.argv[1])
