"""Summarize complete immutable branch/PR inventories and check W241's exact filing paths."""
import gzip
import json
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import urlopen

def read(path):
    p = Path(path)
    raw = p.read_bytes()
    return json.loads(gzip.decompress(raw) if p.suffix == ".gz" else raw)

def snapshot():
    return datetime.now(timezone.utc).isoformat()

def write(name, payload):
    (out / name).write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")

def scope(path, ident):
    value = path.rsplit("/", 1)[-1].removesuffix(".lean")
    return value == ident or (value.rsplit(".R", 1)[0] == ident and value.rsplit(".R", 1)[-1].isdigit())

out = Path("review"); out.mkdir(exist_ok=True)
data = read("heads/state.json.gz")
coverage = {k: data.get(k) for k in ("init","last_pass","final_cutoff","stage","complete","full_coverage","git_heads","scopes","baseline_commit")}
write("global-census.json", coverage)
for owner, row in coverage["git_heads"].items():
    print("GLOBAL", owner, coverage["full_coverage"], "open", row["provider_open_count"], row["inventory_open_count"],
          "missing", len(row["missing_reported_refs"]), "unexplained-heads", len(row["changed_since_baseline_without_recorded_update"]), flush=True)
workers = read("workers/workers.json.gz")
fork = read("fork/fork.json.gz")
files = read("paths/cash-submission-paths.json")
pre = {}
for ident in workers["candidates"]:
    root = ".".join(ident.split(".")[:2])
    parents = {ident, root}
    direct = lambda p: any(scope(p, name) for name in parents)
    row = {"canonical":{p:v for p,v in fork["canonical_relevant_files"].items() if direct(p)},
           "fork_branches":{}, "manifest_matches":{}, "pending_paths":{}}
    for ref, obj in fork["material_fork_files"].items():
        hits = {p:v for p,v in obj["files"].items() if direct(p)}
        if hits: row["fork_branches"][ref] = {"head":obj["head"], "paths":hits}
    for sha, obj in workers["matching_manifests"].items():
        if parents & set(obj["ids"]):
            row["manifest_matches"][sha] = obj
    for r in files["reads"]:
        for p,val in r["response"]["earliest"].items():
            if direct(p):row["pending_paths"].setdefault(p,[]).append([r["source"],r["by"],val])
    pre[ident] = row
    print("TARGET", ident, "canonical", list(row["canonical"]), "fork", list(row["fork_branches"]),
          "active-filing", list(row["pending_paths"]), "manifests", len(row["manifest_matches"]),flush=True)
    for ref, val in row["fork_branches"].items():
        print("MATERIAL",ident,ref, list(val["paths"]),flush=True)
write("candidate-summary.json", {"snapshot":snapshot(),"worker_count":workers["worker_head_count"],
      "distinct_documents":workers["unique_manifest_blobs"],"forks":fork["fork_branches"],
      "canonical":fork["canonical"],"candidate_reviews":pre})
release = read("research/math-fleet/workers/w241/publication/release/clean.json")
p = list(release["files"])
current = {}
for name, by in [("queue",None),("pending","tharunekam"),("pending","lefttosolve2")]:
    args = {"view":"earliest","paths":",".join(p)}
    if by:args["by"] = by
    url = "https://www.lefttosolve.com/api/"+name+"?"+urlencode(args)
    with urlopen(url,timeout=35) as response:
        if response.status != 200:raise ValueError("site did not answer")
        current[name+":"+str(by)] = r = json.load(response)
    if not isinstance(r.get("earliest"),dict) or not set(r["earliest"])<=set(p):
        raise ValueError("unexpected earliest-path response")
    if name=="queue" and r.get("live") is not True:raise ValueError("signed queue not live")
    print("FILING", name, by, json.dumps(r["earliest"], separators=(",",":")),flush=True)
write("current-w241-filing.json", {"snapshot":snapshot(),"files":release["files"],"responses":current})
