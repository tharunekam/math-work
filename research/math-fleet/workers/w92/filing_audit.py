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
            candidate = any(term.lower() in pr["title"].lower() for term in relevant) or (owner == "lefttosolve2" and pr["number"] in filed)
            if candidate:
                REPORT["shortlist"].append([owner, pr["number"], state, pr["headRefOid"]])
            inventory.write(json.dumps([label, pr["number"], pr["headRefOid"], pr["title"], candidate])+"\n")
            record["count"]+=1
        if (record["pages"] == 1 or record["pages"] % 10 == 0):save();inventory.flush();print(label,record["count"],flush=True)
        if after or not page["pageInfo"]["hasNextPage"]:break
        cursor=page["pageInfo"]["endCursor"]
        time.sleep(1)
    record["complete"]=True;save()

def branches():
    """Check every advertised head from one shallow, blobless Git pack."""
    owner = "tharunekam"
    remote = "https://github.com/tharunekam/open-math-agents.git"
    gitdir = Path("fork-census.git")
    if not gitdir.exists():
        subprocess.run(["git", "init", "--bare", "--quiet", str(gitdir)], check=True)
    cmd = ["git", "--git-dir", str(gitdir)]
    subprocess.run(cmd + ["fetch", "--quiet", "--depth=1", "--filter=blob:none",
                          "--no-tags", "--prune", remote,
                          "+refs/heads/*:refs/heads/*"], check=True, timeout=900)
    source = subprocess.check_output(cmd + ["for-each-ref", "--format=%(objectname) %(refname)",
                                             "refs/heads"], text=True)
    refs = [(ref.removeprefix("refs/heads/"), oid) for oid, ref in (line.split() for line in source.splitlines())]
    if not refs:
        raise RuntimeError("fork advertised no branches")
    matches = {}
    for name, oid in refs:
        if oid not in matches:
            found = subprocess.check_output(cmd + ["ls-tree", "--full-tree", oid, "--", ROOT], text=True)
            matches[oid] = found.strip().endswith("\t" + ROOT)
        if matches[oid]:
            observe(owner, name, "branch", ROOT, oid)
    (OUT / "fork-refs.json").write_text(json.dumps(refs))
    (OUT / "fork-path-results.json").write_text(json.dumps(matches))
    REPORT["scans"]["fork_branches"] = {"count":len(refs), "distinct_commits":len(matches), "complete":True}
    print("Fork scanned", len(refs), "branches at", len(matches), "distinct commits", flush=True)
    save()

def inspect_shortlist():
    """Use one public Git transfer per repository for immutable candidate head trees."""
    cmd = ["git", "--git-dir", "fork-census.git"]
    inspected = {}
    for owner in ("tharunekam", "lefttosolve2"):
        rows = [row for row in REPORT.get("shortlist", []) if row[0] == owner]
        oids = sorted({row[3] for row in rows})
        if not oids:
            continue
        remote = f"https://github.com/{owner}/open-math-agents.git"
        subprocess.run(cmd + ["fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
                                    "--stdin", remote], input="\n".join(oids)+"\n", text=True,
                                    check=True, timeout=1200)
        for oid in oids:
            found = subprocess.check_output(cmd + ["ls-tree", "--full-tree", oid, "--", ROOT], text=True)
            inspected[oid] = found.strip().endswith("\t" + ROOT)
        for actor, number, state, oid in rows:
            if inspected[oid]:
                observe(actor, number, state, ROOT, oid)
    REPORT["shortlist_head_count"] = len(inspected)
    (OUT / "shortlist-path-results.json").write_text(json.dumps(inspected))
    save()


try:
    branches()
    pull_scan("tharunekam","OPEN")
    pull_scan("lefttosolve2","MERGED",SINCE)
    pull_scan("lefttosolve2","OPEN")
    pull_scan("lefttosolve2","OPEN",START,True)
    pull_scan("lefttosolve2","MERGED",START,True)
    inspect_shortlist()
    branches()
    queue_url = "https://www.lefttosolve.com/api/pending?view=earliest&by=tharunekam&paths=" + ROOT
    with urllib.request.urlopen(queue_url, timeout=30) as response:
        indexed = json.load(response)
    if "earliest" not in indexed or "asOf" not in indexed:
        raise RuntimeError("official earliest-filing index is unavailable")
    REPORT["official_queue"] = indexed
    REPORT["coverage"] = "All open PR titles and heads; merged titles and heads since cutoff; exact proof-path tree presence at every shortlisted head; independent official exact-path filing index; all fork branch heads checked at the exact path."
    REPORT["complete"]=True
finally:
    inventory.close();save()
