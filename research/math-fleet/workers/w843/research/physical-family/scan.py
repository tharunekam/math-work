"""Inspect the full five-eighths family at each frozen PR head and every live submission-fork tip."""
from datetime import datetime, timedelta, timezone
from hashlib import sha1, sha256
from importlib.util import module_from_spec, spec_from_file_location
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import gzip
import json
import os
import re
import subprocess

here = Path(__file__).resolve().parent
pins = json.loads((here / "inputs.json").read_bytes())
out = Path("native-family-evidence").resolve()
out.mkdir()
def module(path, name, blob):
    content = path.read_bytes()
    assert sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest() == blob
    definition = spec_from_file_location(name, path)
    instance = module_from_spec(definition)
    definition.loader.exec_module(instance)
    return instance
idx = module(here.parent / "global-pr-index/index.py", "census", pins["inventory"]["source"])
native = module(Path("native-reader/research/math-fleet/workers/w840/priority/erdos601-upstream.py"),
                "objects", pins["reader"]["source"])
assert subprocess.check_output(["git","-C","native-reader","rev-parse","HEAD"],text=True).strip() == pins["reader"]["commit"]
native.TARGET = pins["prefix"]
native.OUT = out
def store(name, data):
    return idx.dump(out / (name + ".json.gz"), data)
def archive(record):
    base = "repos/tharunekam/math-work/actions/artifacts/" + str(record["id"])
    meta = json.loads(idx.gh([base]))
    assert meta["workflow_run"]["id"] == record["run"] and meta["workflow_run"]["head_sha"] == record["head"]
    assert meta["digest"] == "sha256:" + record["sha256"] and meta["size_in_bytes"] == record["size"]
    data = idx.gh([base + "/zip"])
    assert len(data) == record["size"] and sha256(data).hexdigest() == record["sha256"]
    z = ZipFile(BytesIO(data))
    assert z.testzip() is None
    return z
def accumulate(destination, new):
    for key, value in new.items():
        if key in destination:
            assert destination[key] == value, key
        destination[key] = value

with archive(pins["roster"]) as z:
    raw = gzip.decompress(z.read("roster.jsonl.gz"))
assert sha256(raw).hexdigest() == pins["prior_roster_sha256"]
baseline = [json.loads(l) for l in raw.splitlines()]
assert len(baseline) == 51754
commits, roots, directories = {}, {}, {}
for rec in pins["shards"]:
    with archive(rec) as z:
        valid = json.loads(z.read("result.json"))
        oldc = json.loads(gzip.decompress(z.read("commits.json.gz")))
        oldr = json.loads(gzip.decompress(z.read("roots.json.gz")))
    assert valid["roster_sha256"] == pins["prior_roster_sha256"] and valid["shard"] == rec["shard"]
    assert not valid["missing_heads"] and not valid["missing_roots"]
    expected = {v["headRefOid"] for v in baseline if int(v["headRefOid"][:8],16) % 8 == rec["shard"]}
    assert set(oldc) == expected and set(oldc.values()) == set(oldr)
    accumulate(commits, oldc)
    accumulate(roots, oldr)
assert set(commits) == {r["headRefOid"] for r in baseline}
print("Verified prior head/root maps for",len(baseline),"PRs and",len(roots),"root trees",flush=True)
prior = {"records": len(baseline), "heads":len(commits), "roots":len(roots)}
def fetch(kind, ids, cache, width):
    missing = set(ids) - cache.keys()
    if missing:
        new, unavailable = native.scan(kind, missing, width)
        assert not unavailable and set(new) == missing
        accumulate(cache, new)
def recover(repo, oids):
    native.REPO = repo
    heads = set(oids)
    fetch("commits", heads, commits, 280)
    relevant_roots = {commits[h] for h in heads}
    fetch("roots", relevant_roots, roots, 280)
    child = set()
    for root in relevant_roots:
        for folder, (mode, ident) in roots[root].items():
            if folder in {"proofs", "reductions"}:
                assert mode in {"40000","040000"}
                child.add(ident)
    fetch("directories", child, directories, 128)
def paths(head):
    result = {}
    for directory, (_, oid) in roots[commits[head]].items():
        if directory in {"proofs","reductions"}:
            for filename, mode, digest in directories[oid]:
                assert mode in {"100644","100755"}
                result[directory + "/" + filename] = digest
    return result
def remote(repo, pattern):
    lines = subprocess.check_output(["git","ls-remote","--refs","https://github.com/"+repo+".git",pattern],text=True).splitlines()
    return {name.removeprefix("refs/heads/"): sha for sha,name in (line.split() for line in lines)}
def state(rows, since):
    idx.delta(rows, since)
    cutoff = (datetime.now(timezone.utc)-timedelta(days=3)).isoformat(timespec="seconds").replace("+00:00","Z")
    return {key:val for key,val in rows.items() if val["state"] == "OPEN" or val.get("mergedAt") and val["mergedAt"] >= cutoff}
def use_existing():
    listing=json.loads(idx.gh(["repos/tharunekam/math-work/actions/runs/"+str(pins["inventory"]["existing"])+"/artifacts?per_page=100"]))
    found=[a for a in listing["artifacts"] if "population" in a["name"] and not a["expired"]]
    if not found:
        return None
    assert len(found)==1
    a=found[0]
    with archive({"id":a["id"],"run":a["workflow_run"]["id"],"head":a["workflow_run"]["head_sha"],"size":a["size_in_bytes"],"sha256":a["digest"].removeprefix("sha256:")}) as z:
        matches=[n for n in z.namelist() if Path(n).name=="population.json.gz"]
        if not matches:
            return None
        assert len(matches)==1
        record=json.loads(gzip.decompress(z.read(matches[0])))
    assert record["observed_open"]==record["provider_open"]
    assert record["original_zip_sha256"]==idx.ORIGINAL_HASH
    return record

frozen=use_existing()
if frozen is None:
    idx.inventory()
    frozen=idx.read(idx.OUT / "population.json.gz")
rows=frozen["rows"]
since=frozen["start"]
requested={v["path"] for v in pins["known_current_proposal"].values()}
requested.update(idx.TARGETS)
passes=[]
for generation in range(6):
    anchor=idx.now()
    rows=state(rows,since)
    open_count=idx.gql("pullRequests(states:OPEN){totalCount}")["pullRequests"]["totalCount"]
    observed=sum(r["state"]=="OPEN" for r in rows.values())
    upstream=pins["upstream"]; fork=pins["fork"]
    canonical=remote(upstream,"refs/heads/main")["main"]
    forks=remote(fork,"refs/heads/*")
    recover(upstream,{r["headRefOid"] for r in rows.values()} | {canonical})
    recover(fork,forks.values())
    at_end=idx.now()
    later=state(dict(rows),anchor)
    final_live=idx.gql("pullRequests(states:OPEN){totalCount}")["pullRequests"]["totalCount"]
    new_forks=remote(fork,"refs/heads/*")
    new_main=remote(upstream,"refs/heads/main")["main"]
    frozen_at=idx.now()
    moved={k for k,v in later.items() if k not in rows or (rows[k]["headRefOid"],rows[k]["state"])!=(v["headRefOid"],v["state"])}
    recover(upstream,{v["headRefOid"] for v in later.values()} | {new_main})
    recover(fork,new_forks.values())
    consistent=final_live==sum(v["state"]=="OPEN" for v in later.values())
    passes.append({"started":anchor,"first_scan_finished":at_end,"final_frozen_at":frozen_at,
                   "objects_verified_at":idx.now(),"observed_open":observed,"provider_open":open_count,
                   "first_versions":len(rows),"final_versions":len(later),"final_provider_open":final_live,
                   "final_observed_open":sum(v["state"]=="OPEN" for v in later.values()),"moved_versions":len(moved),
                   "fork_refs_changed":new_forks!=forks,"main_changed":new_main!=canonical})
    rows=later; forks=new_forks; canonical=new_main
    baseline_paths=paths(canonical)
    def matches(head):
        present=paths(head)
        return {p:oid for p,oid in present.items() if p in requested or baseline_paths.get(p)!=oid}
    hits={n:{"head":v["headRefOid"],"state":v["state"],"hits":hits} for n,v in rows.items() if (hits:=matches(v["headRefOid"]))}
    fork_hits={n:{"head":head,"hits":hits} for n,head in forks.items() if (hits:=matches(head))}
    report={"complete":consistent,"observed":idx.now(),"canonical":canonical,"canonical_family":baseline_paths,
            "requested":sorted(requested),"prior_source_counts":prior,"known_commit_objects":len(commits),
            "known_root_objects":len(roots),"physically_read_directories":len(directories),"passes":passes,
            "upstream_head_hits":hits,"fork_head_hits":fork_hits,"all_fork_branches":len(forks),
            "frozen_at":frozen_at,"scope":"All files are inspected at their recorded immutable head versions. A fresh delta remains necessary before filing. Compared every proof and reduction under the actual registered step, including disproofs and all proposed children. A differing historical ancestor requires its changed-path or merge-base review."}
    store("family-report",report);store("roster",rows);store("fork-roster",forks)
    store("verified-heads",commits);store("verified-root-trees",roots);store("verified-directories",directories)
    print("PHYSICAL_FAMILY",generation,consistent,len(rows),observed,len(directories),len(hits),len(fork_hits),flush=True)
    if consistent:
        break
    rows=later;since=at_end
else:
    raise RuntimeError("Snapshot changed across every reconciliation; all verified objects remain cached in the artifact.")
