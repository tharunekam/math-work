"""Check the actual Git directory entries of a fixed, previously published PR-head inventory."""
import collections
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

WORKER = Path("research/math-fleet/workers/w155")
INVENTORY = WORKER / "evidence/actual-heads.json"
CANONICAL = "3b80c66f41da36eb05ef8ca7f164926edea08519"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
FAMILIES = ("Erdos373.erdos_373", "opg-exact-colorings-of-graphs")
TARGETS = ("Erdos373.erdos_373.variants.maximal_solution.R1.H2.R2.H1",
           "opg-exact-colorings-of-graphs.R2.H1.R1.H1")


def git(repository, *args):
    return subprocess.check_output(
        ["git", "--git-dir=" + str(repository), "-c", "gc.auto=0", *args],
        timeout=280)


def fetch(repository, ids, filter_spec):
    for start in range(0, len(ids), 32):
        batch = ids[start:start + 32]
        print(f"Fetching {filter_spec}, {start+1}..{start+len(batch)} of {len(ids)}", flush=True)
        git(repository, "-c", "protocol.version=2", "-c", "fetch.negotiationAlgorithm=noop",
            "fetch", "--depth=1", "--no-tags", "--no-write-fetch-head", "--no-auto-gc",
            "--filter=" + filter_spec, UPSTREAM, *batch)


def entries(repository, tree):
    records = git(repository, "ls-tree", "-z", tree).rstrip(b"\x00").split(b"\x00")
    result = {}
    for record in records:
        if not record:
            continue
        meta, name = record.split(b"\t", 1)
        result[name.decode()] = meta.split()[2].decode()
    return result


def scan():
    raw = INVENTORY.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\x00" + raw).hexdigest() == "523661e0b07f895aeb3e9a86e03faf5f80f2c776"
    ids = list(json.loads(raw)["heads"].items())
    assert len(ids) == 893
    heads = dict(ids[-325:])
    heads["canonical"] = CANONICAL
    with tempfile.TemporaryDirectory() as tmp:
        roots = Path(tmp) / "roots.git"
        leaves = Path(tmp) / "leaves.git"
        subprocess.run(["git", "init", "-q", "--bare", str(roots)], check=True)
        subprocess.run(["git", "init", "-q", "--bare", str(leaves)], check=True)
        fetch(roots, sorted(set(heads.values())), "tree:1")
        tables = {}
        for pr, commit in heads.items():
            top = entries(roots, commit)
            tables[pr] = {name: top[name] for name in ("proofs", "reductions") if name in top}
        nodes = sorted(set().union(*(set(x.values()) for x in tables.values())))
        fetch(leaves, nodes, "tree:0")
        matches = {}
        for sha in nodes:
            matches[sha] = {n: b for n, b in entries(leaves, sha).items() if n.startswith(FAMILIES)}
        def family_entries(pr):
            return {d + "/" + name: blob for d, sha in tables[pr].items()
                    for name, blob in matches[sha].items()}
        canonical = family_entries("canonical")
        found = collections.defaultdict(list)
        for pr in heads:
            if pr == "canonical":
                continue
            for name, blob in family_entries(pr).items():
                if canonical.get(name) != blob:
                    found[(name, blob)].append(pr)
        result = dict(base=CANONICAL, count=len(heads)-1, heads={k:v for k,v in heads.items() if k!="canonical"},
                      input_git_blob="523661e0b07f895aeb3e9a86e03faf5f80f2c776", distinct_subtrees=len(nodes),
                      baseline=canonical, noncanonical=[dict(path=n, blob=b, prs=prs) for (n,b),prs in sorted(found.items())])
        Path("frozen-head-census.json").write_text(json.dumps(result, indent=2) + "\n")
        for row in result["noncanonical"]:
            print(row["path"],row["blob"], "PR count",len(row["prs"]))
        print("Verified immutable heads", result["count"], "directory trees",len(nodes),flush=True)


if __name__ == "__main__":
    scan()
