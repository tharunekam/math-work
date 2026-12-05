"""Reconcile the latest complete all-author file index with open PRs and recent mergers."""
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
from zipfile import ZipFile

from datetime import datetime, timezone

ROOT = Path.cwd()
OUT = ROOT / "filing-coverage"
OUT.mkdir(exist_ok=True)
worker = "tharunekam/math-work"
source = ROOT / "w68/research/math-fleet/workers/w68/open-batch-index/audit.py"
spec = importlib.util.spec_from_file_location("pinned_pr_inventory", source)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
candidates = ["Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R2.H1","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R2.H3","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H1","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H3","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H4","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H1","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H2","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H3","Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4"]
def ancestors(target):
    points = target.split(".")
    return {".".join(points[:n]) for n in range(2,len(points)+1) if n == 2 or points[n-1].startswith("H")}

cover = {target:{f"proofs/{name}{ending}.lean" for name in ancestors(target) for ending in ("",".disproof")} for target in candidates}
def matching(target, path):
    return path in cover[target] or path.startswith(("proofs/"+target+".R","reductions/"+target+".R"))
def stamp():
    return datetime.now(timezone.utc).isoformat()
def output(name, item):
    (OUT/name).write_text(json.dumps(item, indent=2, sort_keys=True)+"\n")
def inventory_rows(stream):
    for line in stream:
        row=json.loads(line)
        paths=row["paths"];count=row["changed"]
        assert len(paths)==len(set(paths)) and all(isinstance(p,str) and p for p in paths)
        if count is None:
            assert {194321:100795,194681:101539}.get(row["pr"])==len(paths)
        else:
            assert type(count) is int and len(paths)>=count>=0
        yield row
def evaluate(records):
    hits={name:[] for name in candidates}
    for row in records:
        for path in row["paths"]:
            if not path.startswith(("proofs/Erdos107.","reductions/Erdos107.")):
                continue
            for key in candidates:
                if matching(key,path):
                    hits[key].append({k:row[k] for k in ("pr","base","head")} | {"path":path})
    return hits
def lightweight_pulls(budget, updated_since=None):
    """Read the first changed paths in the same GraphQL snapshot as every PR identity."""
    query="""query($cursor:String,$limit:Int!,$state:PullRequestState!,$order:IssueOrderField!,$paths:Boolean!) {
      repository(owner:"lefttosolve2",name:"open-math-agents") {
        pullRequests(first:$limit,after:$cursor,baseRefName:"main",states:[$state],orderBy:{field:$order,direction:DESC}) {
          nodes {number baseRefOid headRefOid mergedAt updatedAt
                 files(first:12) @include(if:$paths) {pageInfo {hasNextPage} nodes {path changeType}}}
          pageInfo {hasNextPage endCursor}
        }
      }
    }"""
    items={}
    recent=(datetime.now(timezone.utc)-dt.timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    reports={}
    for state,order in (("OPEN","CREATED_AT"),("MERGED","UPDATED_AT")):
        if updated_since is not None: order="UPDATED_AT"
        cursor=None
        count=pages=short=0
        while True:
            budget.check()
            # A very large diff can time out its file field; the roster-only fallback
            # preserves every head for the native complete-DAG path check below.
            page=None
            for limit,with_paths in ((100,True),(30,True),(100,False),(30,False)):
                request={"query":query,"variables":{"cursor":cursor,"limit":limit,"paths":with_paths,"state":state,"order":order}}
                try:
                    response=audit.api_json(["graphql","--input","-"],payload=request,timeout=85)
                    candidate=response["data"]["repository"]["pullRequests"]
                    if candidate is None or any(not p for p in candidate["nodes"]):continue
                    # Ignore file resolver errors only when the parent identity is intact.
                    errors=response.get("errors",[])
                    if any("files" not in error.get("path",[]) for error in errors):continue
                    damaged={error["path"][3] for error in errors if len(error.get("path",[]))>=5 and isinstance(error["path"][3],int)}
                    for i in damaged:
                        candidate["nodes"][i].pop("files",None)
                    page=candidate;break
                except (audit.ApiFailure,KeyError,TypeError,subprocess.TimeoutExpired):
                    continue
            if page is None:raise RuntimeError("Could not read a complete listing at cursor "+str(cursor))
            pages+=1
            for pr in page["nodes"]:
                audit.version(pr)
                if state=="MERGED" and (not pr["mergedAt"] or pr["mergedAt"]<recent):continue
                if updated_since and pr["updatedAt"]<updated_since:continue
                files=pr.pop("files",None)
                items[pr["number"]]=pr;count+=1
                if cache.get(pr) is not None or files is None or files["pageInfo"]["hasNextPage"]:continue
                parts=files.get("nodes")
                if not parts or any(not f or f["changeType"] not in ("ADDED","MODIFIED","DELETED") for f in parts):continue
                paths={f["path"] for f in parts}
                if len(paths)!=len(parts):continue
                cache.put(dict(pr,changedFiles=len(paths)),paths,method="github-complete-files-same-response")
                short+=1
            if pages%25==0:print("GraphQL",state,pages,count,short,flush=True)
            bound=updated_since or (recent if state=="MERGED" else None)
            if not page["pageInfo"]["hasNextPage"] or bound and any(pr["updatedAt"]<bound for pr in page["nodes"]):break
            cursor=page["pageInfo"]["endCursor"]
            if not cursor:raise ValueError("incomplete PR cursor")
        reports[state]={"pages":pages,"listed":count,"complete_small_diffs":short}
    return items,reports,recent

archive=ROOT/"w245.zip"
assert hashlib.sha256(archive.read_bytes()).hexdigest()=="f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28"
cache=audit.Cache(OUT/"immutable.sqlite")
with ZipFile(archive) as z:
    recorded=json.loads(z.read("clearance.json"))
    terminal=recorded["terminal_profiles"]
    assert terminal["all_listed"]==terminal["checked"]==6464 and terminal["gaps"]==0
    with z.open("current-changed-paths.jsonl.gz") as raw,gzip.GzipFile(fileobj=raw) as stream:
        rows=list(inventory_rows(stream))
    assert len({r["pr"] for r in rows})==len(rows)==6464
    for row in rows:
        cache.put({"number":row["pr"],"baseRefOid":row["base"],"headRefOid":row["head"],"changedFiles":row["changed"]},row["paths"],method="pinned-W245-complete-index")
summary={"as_of":stamp(),"prior_run":47542558178,"prior_heads":len(rows),"previous_cutoff":terminal["check_end"],"previous_hits":evaluate(rows),"complete_at_new_cutoff":False}
output("coverage.json",summary)
print("IMMUTABLE_BASELINE "+json.dumps({k:summary[k] for k in ("prior_heads","previous_cutoff","previous_hits")}),flush=True)
budget=audit.Budget(200)
start=(datetime.now(timezone.utc)-dt.timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
items,roster,since=lightweight_pulls(budget)
unseen={n:p for n,p in items.items() if cache.get(p) is None}
summary.update(roster=roster,recent_mergers_since=since,new_versions=len(unseen),before_native=stamp())
output("coverage.json",summary)
print("CURRENT_ROSTER "+json.dumps(roster)+" new versions "+str(len(unseen)),flush=True)
repo=ROOT/"pr-objects.git"
errors=audit.full_history_stage(unseen,cache,budget,repo)
updates,delta_roster,_=lightweight_pulls(budget,start)
items.update(updates)
errors.update(audit.full_history_stage({n:p for n,p in updates.items() if cache.get(p) is None},cache,budget,repo))
summary["terminal_updated_since"]=start
summary["terminal_roster"]=delta_roster
gaps=[]
current=[]
for n,p in sorted(items.items()):
    evidence=cache.get(p)
    if evidence is None:
        gaps.append({"pr":n,"base":p["baseRefOid"],"head":p["headRefOid"],"error":errors.get(n,"unverified revision")})
        continue
    current.append({"pr":n,"base":p["baseRefOid"],"head":p["headRefOid"],"changed":evidence[0],"paths":json.loads(evidence[1])})
summary.update(checked=len(current),unresolved=len(gaps),current_hits=evaluate(current),complete_at_new_cutoff=not gaps,finished=stamp())
output("coverage.json",summary)
output("gaps.json",gaps)
with gzip.open(OUT/"verified-paths.jsonl.gz","wt") as f:
    for row in current:print(json.dumps(row,separators=(",",":")),file=f)
print("CURRENT_RESULT "+json.dumps(summary),flush=True)
if gaps:raise RuntimeError("Unverified PR versions remain: "+str(len(gaps)))
