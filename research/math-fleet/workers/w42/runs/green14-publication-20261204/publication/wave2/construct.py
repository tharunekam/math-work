"""Build and verify the proposed 24 additions in an isolated local Git object store."""
import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("base", help="previously fetched exact canonical commit")
parser.add_argument("--simulate-wave1", action="store_true", help="simulate the nine-file upstream commit for a prospective tree")
args = parser.parse_args()
root = Path.cwd()
out = Path(__file__).resolve().parent
repo = out / "objects.git"
canonical = root / "w42_green14_wave1_prep/canonical.git"
archive = root / "w42_publisher_supersession"
wave2 = json.loads((root / "green14_wave2_recovery/manifest.json").read_bytes())
wave1 = json.loads((root / "w42_green14_wave1_prep/trees.json").read_bytes())["rows"]
policy = json.loads(next((root / "green14_wave2_check").rglob("request.json")).read_bytes())
if not repo.exists():
    subprocess.run(["git", "init", "--bare", "-q", str(repo)], check=True)
env = dict(os.environ, GIT_ALTERNATE_OBJECT_DIRECTORIES=str(canonical / "objects"), GIT_NO_LAZY_FETCH="1",
           GIT_AUTHOR_NAME="Local construction", GIT_AUTHOR_EMAIL="dry-run@localhost",
           GIT_COMMITTER_NAME="Local construction", GIT_COMMITTER_EMAIL="dry-run@localhost")
def git(*commands, data=None):
    return subprocess.check_output(["git", "-C", str(repo), *commands], input=data, env=env)
def ident(*commands, data=None):
    return git(*commands, data=data).decode().strip()
def read_tree(tree):
    entries = {}
    for raw in git("ls-tree", "-z", tree).split(b"\0"):
        if raw:
            header, name = raw.split(b"\t", 1)
            entries[name] = header
    return entries
def overlay(tree, rows):
    top = read_tree(tree)
    for dirname in sorted({r["path"].split("/")[0] for r in rows}):
        d = dirname.encode()
        children = read_tree(top[d].split()[-1].decode())
        for row in rows:
            directory, name = row["path"].split("/")
            if directory == dirname:
                assert name.encode() not in children, row["path"]
                children[name.encode()] = b"100644 blob " + row["git_blob"].encode()
        top[d] = b"040000 tree " + write_tree(children).encode()
    return write_tree(top)
def write_tree(entries):
    data = b"".join(v + b"\t" + k + b"\0" for k, v in entries.items())
    return ident("mktree", "--missing", "-z", data=data)
def path_map(ref, paths):
    output = ident("ls-tree", ref, "--", *sorted(paths))
    return {line.split("\t")[1]: line.split()[2] for line in output.splitlines()}
def commit(tree, parent, message):
    return ident("commit-tree", tree, "-p", parent, "-m", message)
def verify_source(row):
    data = (archive / row["source"]).read_bytes()
    assert len(data) == row["bytes"] and hashlib.sha256(data).hexdigest() == row["sha256"]
    assert ident("hash-object", "-w", "--stdin", data=data) == row["git_blob"]
def direct_proofs(row):
    target = Path(row["path"]).stem
    if row["kind"] == "reduction":
        target = re.sub(r"\.R[0-9]+$", "", target)
    parents = [target[:match.start()] for match in re.finditer(r"\.R[0-9]+\.H[0-9]+(?=\.|$)", target)]
    return {"proofs/" + p + ".lean" for p in [target, *parents]}
base = ident("rev-parse", args.base + "^{commit}")
assert re.fullmatch(r"[0-9a-f]{40}", args.base) and base == args.base
header = ident("cat-file", "-p", base).split("\n\n", 1)[0]
committer = next(line for line in header.splitlines() if line.startswith("committer "))
env["GIT_AUTHOR_DATE"] = env["GIT_COMMITTER_DATE"] = "@" + " ".join(committer.split()[-2:])
rows = wave2["files"]
assert len(rows) == len({r["path"] for r in rows}) == 24
assert len(set(r["path"] for r in wave1) & set(r["path"] for r in rows)) == 0
for row in rows:
    verify_source(row)
    verdict = (archive / row["archived_verdict"]).read_bytes()
    assert hashlib.sha256(verdict).hexdigest() == row["archived_verdict_sha256"]
    v = json.loads(verdict)
    assert v["verdict"] == "accepted" and v["file"] == row["path"] and v["target"] == row["lean_target"]
input_pins = {r["path"]:r["git_blob"] for r in policy["canonical_inputs"]}
input_pins["tools/batch_pr.sh"] = policy["batch_pr_blob"]
assert path_map(base, input_pins) == input_pins, "canonical checker, catalog or ancestor changed"
covers = set.union(*(direct_proofs(row) for row in rows))
occupancy = path_map(base, covers | {r["path"] for r in rows})
assert not occupancy, f"candidate path or covering proof occupied: {occupancy}"
required = {r["path"]: r["git_blob"] for r in wave2["wave1_prerequisites"]}
prior = path_map(base, [r["path"] for r in wave1])
base_tree = ident("rev-parse", base + "^{tree}")
batch_parent = base
parent_tree = base_tree
if args.simulate_wave1:
    missing = []
    for row in wave1:
        if row["path"] in prior:
            assert prior[row["path"]] == row["git_blob"]
        else:
            verify_source(row)
            missing.append(row)
    if missing:
        parent_tree = overlay(base_tree, missing)
        batch_parent = commit(parent_tree, base, "LOCAL DRY RUN: model the canonical nine-file wave 1")
assert path_map(parent_tree, required) == required, "wait for both exact wave-one parent blobs on upstream main"
reductions = [r for r in rows if r["kind"] == "reduction"]
proofs = [r for r in rows if r["kind"] == "proof"]
phase = overlay(parent_tree, reductions)
for row in proofs:
    dep = row["prerequisite"]
    assert path_map(phase, [dep["path"]]) == {dep["path"]:dep["git_blob"]}
tree = overlay(phase, proofs)
head = commit(tree, batch_parent, "[batch] Green14 gap-112: six reductions and eighteen checked case proofs")
expected = {r["path"]:r["git_blob"] for r in rows}
raw_diff = ident("diff-tree", "--no-commit-id", "-r", "--name-status", "--no-renames", batch_parent, head)
assert set(raw_diff.splitlines()) == {"A\t"+p for p in expected}
assert path_map(tree, expected) == expected
evidence = {"canonical_observation":base, "canonical_base_tree":base_tree, "mode":"simulated_wave1" if args.simulate_wave1 else "actual_landed_parents",
    "wave1_paths_actually_present":prior, "required_wave1_blobs_actually_present":path_map(base, required), "required_wave1_blobs":required,
    "dry_run_parent":batch_parent, "dry_run_parent_tree":parent_tree, "reduction_phase_tree":phase, "dry_run_head":head,"dry_run_tree":tree,
    "canonical_locked_inputs":input_pins,"absent_candidates_and_covering_proofs":sorted(covers | set(expected)),
    "expected_diff":expected, "groups":{r["seq"]:[p["seq"] for p in proofs if p["prerequisite"]["seq"]==r["seq"]] for r in reductions},
    "scope":"Local objects only. A simulated parent is never a publication base. Actual filing also requires priority, ownership and fresh receipt review."}
name = ("simulated" if args.simulate_wave1 else "actual") + "-" + base[:12] + ".json"
(out / name).write_text(json.dumps(evidence, indent=2) + "\n")
print(name, "parent", batch_parent, "phase", phase, "head", head, "tree", tree, "additions", len(expected))
