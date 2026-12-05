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
        assert len(row["paths"]) >= row["changed"] >= 0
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
    """GraphQL lists every open main-bound PR and merged main-bound PRs for the last day."""
    query="""query($cursor:String,$state:PullRequestState!,$order:IssueOrderField!) {
      repository(owner:"lefttosolve2",name:"open-math-agents") {
        pullRequests(first:100,after:$cursor,baseRefName:"main",states:[$state],orderBy:{field:$order,direction:DESC}) {
          nodes {number baseRefOid headRefOid mergedAt updatedAt}
          pageInfo {hasNextPage endCursor}
        }
      }
    }"""
    items={}
    now=datetime.now(timezone.utc)
    recent=(now-dt.timedelta(days=1)).isoformat()
    reports={}
    for state,order in (("OPEN","CREATED_AT"),("MERGED","UPDATED_AT")):
        if updated_since is not None: order="UPDATED_AT"
        cursor=None
        count=pages=0
        while True:
            budget.check()
            request={"query":query,"variables":{"cursor":cursor,"state":state,"order":order}}
            response=audit.api_json(["graphql","--input","-"],payload=request)
            if response.get("errors"):raise RuntimeError(str(response["errors"])[:350])
            page=response["data"]["repository"]["pullRequests"]
            pages+=1
            for pr in page["nodes"]:
                audit.version(pr)
                if state=="MERGED" and (not pr["mergedAt"] or pr["mergedAt"]<recent):continue
                if updated_since and pr["updatedAt"] < updated_since:continue
                items[pr["number"]]=pr
                count+=1
            bound=updated_since or (recent if state=="MERGED" else None)
            if not page["pageInfo"]["hasNextPage"] or bound and any(pr["updatedAt"]<bound for pr in page["nodes"]):break
            cursor=page["pageInfo"]["endCursor"]
            if not cursor:raise ValueError("incomplete PR cursor")
        reports[state]={"pages":pages,"listed":count}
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
budget=audit.Budget(105)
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
