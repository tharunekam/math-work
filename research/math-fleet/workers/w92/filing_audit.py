"""Index every PR in scope, inspect relevant file manifests, and cross-check the official path index."""
import datetime as dt
import json
import os
import subprocess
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
            if attempt == 5:
                raise
            retry_after = getattr(exc, "headers", {}).get("Retry-After", "0") if isinstance(exc, urllib.error.HTTPError) else "0"
            delay = max(int(retry_after) if retry_after.isdigit() else 0, min(60, 2**attempt))
            print("Retrying GitHub read in", delay, "seconds:", str(exc)[:200], flush=True)
            time.sleep(delay)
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
    fields="number title state updatedAt mergedAt headRefOid"
    if "shortlist" not in REPORT:
        REPORT["shortlist"] = []
    relevant = {"Erdos470", "Erdős470", "Erdos 470", "Erdős 470", "weird number", "weird prime"}
    filed = {192808, 192803, 190309, 187015, 175597, 135742, 183348, 183288, 182318, 181558, 181221, 180722, 170337, 27725}
    query="query($o:String!,$c:String){repository(owner:$o,name:\"open-math-agents\"){pullRequests(first:100,after:$c,states:"+state+",orderBy:{field:"+sort+",direction:"+order+"}){totalCount nodes{"+fields+"} pageInfo{endCursor hasNextPage}}}}"
    while True:
        page=graphql(query,{"o":owner,"c":cursor})["repository"]["pullRequests"]
        record["pages"]+=1;record["connection_total"]=page["totalCount"]
        for pr in page["nodes"]:
            if since and pr["updatedAt"]<since:
                after=True;break
            if state=="MERGED" and pr["mergedAt"]<since:continue
            paths = []
            candidate = any(term.lower() in pr["title"].lower() for term in relevant) or (owner == "lefttosolve2" and pr["number"] in filed)
            if candidate:
                file_cursor = None
                while True:
                    query_files = 'query($o:String!,$p:Int!,$c:String){repository(owner:$o,name:"open-math-agents"){pullRequest(number:$p){changedFiles files(first:100,after:$c){nodes{path changeType} pageInfo{endCursor hasNextPage}}}}}'
                    detail = graphql(query_files, {"o":owner, "p":pr["number"], "c":file_cursor})["repository"]["pullRequest"]
                    files = detail["files"]
                    paths.extend(files["nodes"])
                    if not files["pageInfo"]["hasNextPage"]:
                        break
                    file_cursor = files["pageInfo"]["endCursor"]
                if len(paths) != detail["changedFiles"]:
                    raise RuntimeError("changed-file count mismatch for "+str(pr["number"]))
                for file in paths:
                    if file["changeType"] != "DELETED":
                        observe(owner, pr["number"], state, file["path"], pr["headRefOid"])
                REPORT["shortlist"].append([owner, pr["number"], len(paths)])
            inventory.write(json.dumps([label,pr["number"],pr["headRefOid"],pr["title"],len(paths) if candidate else None])+"\n")
            record["count"]+=1
        if (record["pages"] == 1 or record["pages"] % 10 == 0):save();inventory.flush();print(label,record["count"],flush=True)
        if after or not page["pageInfo"]["hasNextPage"]:break
        cursor=page["pageInfo"]["endCursor"]
        time.sleep(1)
    record["complete"]=True;save()

def branches():
    owner = "tharunekam"
    remote = "https://github.com/tharunekam/open-math-agents.git"
    source = subprocess.check_output(["git", "ls-remote", "--heads", remote], text=True)
    refs = [(ref.removeprefix("refs/heads/"), oid) for oid, ref in (line.split() for line in source.splitlines())]
    if not refs:
        raise RuntimeError("fork advertised no branches")
    print("Fork advertised", len(refs), "branches", flush=True)
    cache_file = OUT / "fork-path-results.json"
    cache = json.loads(cache_file.read_text()) if cache_file.exists() else {}
    for name, oid in refs:
        if oid not in cache:
            url = f"https://raw.githubusercontent.com/{owner}/open-math-agents/{oid}/{ROOT}"
            for attempt in range(6):
                try:
                    req = urllib.request.Request(url, method="GET", headers={"User-Agent":"math-work-proof-census"})
                    with urllib.request.urlopen(req, timeout=30) as response:
                        response.read(256)
                        cache[oid] = response.status == 200
                    break
                except urllib.error.HTTPError as exc:
                    if exc.code == 404:
                        cache[oid] = False
                        break
                    if attempt == 5 or exc.code not in (429, 500, 502, 503, 504):
                        raise
                    delay = exc.headers.get("Retry-After", "0")
                    time.sleep(max(int(delay) if delay.isdigit() else 0, 2**attempt))
            cache_file.write_text(json.dumps(cache))
            time.sleep(0.15)
        if cache[oid]:
            observe(owner, name, "branch", ROOT, oid)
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
    queue_url = "https://www.lefttosolve.com/api/pending?view=earliest&by=tharunekam&paths=" + ROOT
    with urllib.request.urlopen(queue_url, timeout=30) as response:
        indexed = json.load(response)
    if "earliest" not in indexed or "asOf" not in indexed:
        raise RuntimeError("official earliest-filing index is unavailable")
    REPORT["official_queue"] = indexed
    REPORT["coverage"] = "All open PR titles and heads; merged titles and heads since cutoff; exact changed files for family candidates; independent official exact-path filing index; all fork branch heads checked at the exact path."
    REPORT["complete"]=True
finally:
    inventory.close();save()
