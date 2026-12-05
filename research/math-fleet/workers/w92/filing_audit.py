"""Inventory changed files of all open and recently merged PRs and inspect every submission-fork branch."""
import datetime as dt
import json
import os
from pathlib import Path
import time
import urllib.error
import urllib.request

TARGET = "Erdos470.erdos_470.parts.ii"
ROOT = "proofs/" + TARGET + ".lean"
START = dt.datetime.now(dt.timezone.utc).isoformat().replace("+00:00", "Z")
SINCE = "2026-12-03T00:00:00Z"
OUT = Path("census-result")
OUT.mkdir(exist_ok=True)
REPORT = {"start": START, "since": SINCE, "target": ROOT, "scans": {}, "family": [], "exact_matches": [], "complete": False}
inventory = (OUT/"prs.jsonl").open("w")

def save():
    (OUT/"summary.json").write_text(json.dumps(REPORT,indent=2)+"\n")

def graphql(query, variables):
    for attempt in range(6):
        req = urllib.request.Request("https://api.github.com/graphql", json.dumps({"query":query,"variables":variables}).encode(), headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Content-Type":"application/json","User-Agent":"math-work-proof-census"})
        try:
            with urllib.request.urlopen(req,timeout=60) as resp:
                value=json.load(resp)
            if value.get("errors"):
                raise RuntimeError(str(value["errors"])[:250])
            return value["data"]
        except (OSError, RuntimeError) as exc:
            if attempt==5: raise
            time.sleep(min(60,2**attempt))
    raise RuntimeError("query failed")

def observe(owner, number, state, path, head):
    if path.startswith(("proofs/"+TARGET,"reductions/"+TARGET,"statements/"+TARGET)):
        row={"owner":owner,"number":number,"state":state,"path":path,"head":head}
        REPORT["family"].append(row)
        if path==ROOT: REPORT["exact_matches"].append(row)

def pull_scan(owner, state, since=None, delta=False):
    sort="UPDATED_AT" if since else "CREATED_AT"
    order="DESC" if since else "ASC"
    label=owner+"/"+state+("/delta" if delta else "")
    record={"count":0,"pages":0,"complete":False}; REPORT["scans"][label]=record
    cursor=None; after=False
    fields="number state updatedAt mergedAt headRefOid changedFiles files(first:12){nodes{path} pageInfo{endCursor hasNextPage}}"
    query="query($o:String!,$c:String){repository(owner:$o,name:\"open-math-agents\"){pullRequests(first:100,after:$c,states:"+state+",orderBy:{field:"+sort+",direction:"+order+"}){totalCount nodes{"+fields+"} pageInfo{endCursor hasNextPage}}}}"
    while True:
        page=graphql(query,{"o":owner,"c":cursor})["repository"]["pullRequests"]
        record["pages"]+=1;record["connection_total"]=page["totalCount"]
        for pr in page["nodes"]:
            if since and pr["updatedAt"]<since:
                after=True;break
            if state=="MERGED" and pr["mergedAt"]<since:continue
            files=pr["files"];paths=[f["path"] for f in files["nodes"]]
            while files["pageInfo"]["hasNextPage"]:
                more="query($o:String!,$p:Int!,$c:String!){repository(owner:$o,name:\"open-math-agents\"){pullRequest(number:$p){files(first:100,after:$c){nodes{path} pageInfo{endCursor hasNextPage}}}}}"
                files=graphql(more,{"o":owner,"p":pr["number"],"c":files["pageInfo"]["endCursor"]})["repository"]["pullRequest"]["files"]
                paths.extend(f["path"] for f in files["nodes"])
            if len(paths)!=pr["changedFiles"]:raise RuntimeError("changed-file count mismatch for "+str(pr["number"]))
            for path in paths:observe(owner,pr["number"],state,path,pr["headRefOid"])
            inventory.write(json.dumps([label,pr["number"],pr["headRefOid"],len(paths)])+"\n")
            record["count"]+=1
        if record["pages"]%10==0:save();inventory.flush();print(label,record["count"],flush=True)
        if after or not page["pageInfo"]["hasNextPage"]:break
        cursor=page["pageInfo"]["endCursor"]
    record["complete"]=True;save()

def branches():
    owner="tharunekam"; cursor=None; refs=[]
    while True:
        query='query($o:String!,$c:String){repository(owner:$o,name:"open-math-agents"){refs(first:100,after:$c,refPrefix:"refs/heads/"){nodes{name target{oid}} pageInfo{endCursor hasNextPage}}}}'
        page=graphql(query,{"o":owner,"c":cursor})["repository"]["refs"]
        refs.extend((x["name"],x["target"]["oid"]) for x in page["nodes"])
        if not page["pageInfo"]["hasNextPage"]:break
        cursor=page["pageInfo"]["endCursor"]
    for n in range(0,len(refs),40):
        group=refs[n:n+40]
        fields=" ".join(f'b{i}:object(expression:"{oid}:{ROOT}"){{oid}}' for i,(_,oid) in enumerate(group))
        data=graphql('query{repository(owner:"tharunekam",name:"open-math-agents"){'+fields+'}}',{})["repository"]
        for i,(name,oid) in enumerate(group):
            if data[f"b{i}"] is not None:observe(owner,name,"branch",ROOT,oid)
    REPORT["scans"]["fork_branches"]={"count":len(refs),"complete":True}
    (OUT/"fork-refs.json").write_text(json.dumps(refs));save()

try:
    branches()
    pull_scan("tharunekam","OPEN")
    pull_scan("lefttosolve2","MERGED",SINCE)
    pull_scan("lefttosolve2","OPEN")
    pull_scan("lefttosolve2","OPEN",START,True)
    pull_scan("lefttosolve2","MERGED",START,True)
    branches()
    REPORT["complete"]=True
finally:
    inventory.close();save()
