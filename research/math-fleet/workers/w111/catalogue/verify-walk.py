"""Independently reconstruct the snapshot's forest and logical closure, and exercise its journal in isolation."""
import argparse
import collections
import csv
import gzip
import hashlib
import importlib.util
import io
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--snapshot", type=Path, default=Path(__file__).resolve().parent)
args = parser.parse_args()
snap = args.snapshot.resolve()
os.chdir(snap)
spec = importlib.util.spec_from_file_location("production_walk", snap / "walk.py")
walk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(walk)
with gzip.open("roots.tsv.gz", "rt", newline="") as source:
    roster = {r["id"]: r for r in csv.DictReader(source, delimiter="\t")}
with gzip.open("graph.tsv.gz", "rt") as source:
    graph = [line.rstrip("\n").split("\t") for line in source]
outcomes, has_statement, parent, branch, pending = {}, set(), {}, {}, {}
all_ids = set(roster)
arity = collections.Counter()
for target, folder, val in graph:
    if folder == "proofs":
        outcomes[target] = val
        all_ids.add(target)
    elif folder == "statements":
        has_statement.add(target)
        all_ids.add(target)
    elif folder == "reductions":
        owner, rno = target.rsplit(".R", 1)
        all_ids.add(owner)
        hnos = [int(x) for x in val]
        assert hnos == list(range(1, len(hnos) + 1))
        assert 2 <= len(hnos) <= 4
        arity[len(hnos)] += 1
        children = [target + ".H" + str(n) for n in hnos]
        pending[target] = set(children)
        for hno, child in zip(hnos, children):
            assert child not in parent
            parent[child] = owner
            branch[child] = (target, int(rno), hno)
            all_ids.add(child)
    else:
        raise ValueError(folder)
assert not set(roster) & parent.keys()
root_ids = all_ids - parent.keys()
upstream_extra = sorted(root_ids - roster.keys())
unlinked = [k for k in root_ids if ".R" in k and re.search(r"\.R\d+\.H\d+$", k)]
assert not unlinked
affirmed = {key for key, val in outcomes.items() if val == "solution"}
queue = collections.deque(affirmed)
while queue:
    key = queue.popleft()
    if key not in parent:
        continue
    rid = branch[key][0]
    pending[rid].discard(key)
    owner = parent[key]
    if not pending[rid] and owner not in affirmed and owner not in outcomes:
        affirmed.add(owner)
        queue.append(owner)
refuted = {branch[k][0] for k, pol in outcomes.items() if k in branch and pol == "disproof"}
ancestry = {}
for key in all_ids:
    chain, path = [], []
    node = key
    while node in parent:
        chain.append(node)
        assert len(chain) <= 100
        _, reduce_no, hyp_no = branch[node]
        path.append((reduce_no, hyp_no))
        node = parent[node]
    ancestry[key] = (node, tuple(reversed(path)))
ordinals = {root: i for i, root in enumerate([*roster, *upstream_extra])}
order = sorted(all_ids, key=lambda k: (ordinals[ancestry[k][0]], ancestry[k][1]))
snapshot_status = {}
for key in order:
    root = ancestry[key][0]
    if key in outcomes:
        verdict = "canonical-" + outcomes[key]
    elif roster.get(key, {}).get("solved") == "true":
        verdict = "site-solved"
    elif key in affirmed:
        verdict = "reduction-complete"
    elif key in branch and branch[key][0] in refuted:
        verdict = "refuted-branch"
    elif key in parent and snapshot_status[parent[key]] in {
        "canonical-disproof", "canonical-solution", "canonical-present", "site-solved",
        "refuted-branch", "covered-ancestor", "reduction-complete"
    }:
        verdict = "covered-ancestor"
    elif root not in roster:
        verdict = "outside-live-roster"
    elif key not in has_statement and roster.get(key, {}).get("kind") == "unformalized":
        verdict = "needs-statement"
    else:
        verdict = "needs-proof"
    snapshot_status[key] = verdict
production = list(walk.read_index())
assert production == list(snapshot_status.items()), "Targets, order or status differ from independent graph calculation"
digest = hashlib.sha256("".join(f"{k}\t{v}\n" for k,v in production).encode()).hexdigest()

with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    meta = folder / "graph-meta.json"
    meta.write_text(json.dumps({"upstream": "0" * 40}))
    source = io.StringIO()
    w = csv.DictWriter(source, fieldnames=["id", "kind", "solved"], delimiter="\t")
    w.writeheader()
    for name in ["A", "B", "C", "D"]:
        w.writerow(dict(id=name, kind="open", solved="false"))
    (folder / "roots.tsv.gz").write_bytes(gzip.compress(source.getvalue().encode(), mtime=0))
    raw = (
        "A.R1\treductions\t12\nA.R1.H1\tproofs\tdisproof\nA.R1.H2.R1\treductions\t12\n"
        "A.R2\treductions\t12\nA.R2.H1\tproofs\tsolution\n"
        "B.R1\treductions\t12\nB.R1.H1\tproofs\tsolution\nB.R1.H2.R1\treductions\t12\n"
        "B.R1.H2.R1.H1\tproofs\tsolution\nB.R1.H2.R1.H2\tproofs\tsolution\n"
    )
    (folder / "graph.tsv.gz").write_bytes(gzip.compress(raw.encode(), mtime=0))
    def run(*cmd, success=True):
        result = subprocess.run([sys.executable, str(snap / "walk.py"), *cmd], cwd=folder, text=True, capture_output=True, env={**os.environ, "WALK_OWNER":"qa"})
        assert (result.returncode == 0) == success, (cmd, result.stderr)
        return result.stdout.strip()
    previous = Path.cwd()
    os.chdir(folder)
    try:
        toy = dict(walk.read_index())
    finally:
        os.chdir(previous)
    assert toy["A"] == "needs-proof" and toy["A.R1.H2"] == "refuted-branch"
    assert toy["A.R1.H2.R1.H1"] == "covered-ancestor" and toy["A.R2.H2"] == "needs-proof"
    assert toy["B"] == toy["B.R1.H2"] == "reduction-complete"
    assert run("next").split("\t")[1] == "A"
    run("record", "A", "deferred", "waiting", "evidence:1")
    run("record", "A", "deferred", "waiting", "evidence:1")
    journal = folder / "decisions.jsonl"
    assert len(journal.read_text().splitlines()) == 1
    assert run("next", "--deferred").split("\t")[1] == "A"
    run("record","C","active","owned","evidence:2")
    assert run("next") == "active\tC"
    run("record","D","active","owned","evidence:3",success=False)
    run("record","C","ready","accepted","evidence:4")
    run("record","A","reopen","clear","evidence:5")
    assert run("next").split("\t")[1] == "A"
    run("record", "unknown", "active", "test", "evidence", success=False)
    run("record","B","active","already solved","evidence",success=False)
    run("record","C","submitted","different owner","evidence","--owner","another",success=False)
    def compete(named):
        target, owner = named
        return subprocess.run([sys.executable, str(snap / "walk.py"), "record", target, "active", "concurrency",
            "fixture", "--owner", owner], cwd=folder, capture_output=True).returncode
    with ThreadPoolExecutor(4) as pool:
        attempts = list(pool.map(compete, [("A","one"), ("D","two"), ("A","three"), ("D","four")]))
    assert attempts.count(0) == 1, attempts
    active_target = run("next").split("\t")[1]
    original_epoch = json.loads(run("audit"))["snapshot_epoch"]
    meta.write_text(json.dumps({"upstream":"1" * 40}))
    run("next", success=False)
    run("record", "A", "deferred", "stale epoch","evidence",success=False)
    run("migrate", "--from-snapshot", "bad", "--evidence","fixture",success=False)
    run("migrate", "--from-snapshot", original_epoch, "--evidence","reviewed fixture")
    assert run("next") == "active\t" + active_target
    run("migrate", "--from-snapshot", original_epoch, "--evidence","repeat",success=False)
    state = json.loads(run("audit"))
    assert state["recorded_latest"] == {"ready":1, "active":1}
    journal.write_text(json.dumps(dict(id="A", decision="deferred", reason="legacy test", evidence=["fixture"],
        snapshot=state["ordered_id_status_sha256"])) + "\n")
    run("next", success=False)
    run("migrate", "--from-snapshot", state["ordered_id_status_sha256"], "--same-legacy-roster", "--evidence", "reviewed exact snapshot")
    assert run("next","--deferred").split("\t")[1] == "A"
    with journal.open("a") as target:
        target.write('{"id":')
    run("next", success=False)
print(json.dumps({
  "ordered_id_status_sha256": digest, "snapshot_epoch": walk.snapshot_epoch(),
  "roots_gzip_sha256": hashlib.sha256((snap / "roots.tsv.gz").read_bytes()).hexdigest(),
  "walk_source_sha256": hashlib.sha256((snap / "walk.py").read_bytes()).hexdigest(), "site_roots": len(roster), "unique_hypotheses": len(parent),
  "upstream_only_roots": upstream_extra, "upstream_only_hypotheses": sum(root not in roster for key, (root, _) in ancestry.items() if key in parent),
  "unlinked_step_ids": unlinked, "total_distinct_targets": len(all_ids),
  "reduction_arities": arity, "maximum_nesting_depth": max(len(value[1]) for value in ancestry.values()),
  "snapshot_classes": collections.Counter(snapshot_status.values()), "disproved_step_branches": len(refuted),
  "independent_order_and_status_match": True,
  "synthetic_checks": ["sibling of disproved step", "descendant of refuted branch", "alternative branch still open", "recursive proof closure",
      "idempotent replay", "deferred review", "resumption of active proof", "second active rejected sequentially", "reopen", "unknown ID rejected",
      "ineligible activation rejected", "conflicting owner rejected", "four simultaneous competing claims yield one active owner",
      "stale epoch blocked even when IDs/status unchanged", "reviewed explicit migration preserves pending work",
      "repeated migration rejected", "legacy projection migration preserves reviewed deferrals", "truncated journal fails closed"]
}, indent=2))
