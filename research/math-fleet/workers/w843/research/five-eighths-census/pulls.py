"""Read live exact eligibility and all public PR heads covering the registered five-eighths step."""
from datetime import datetime, timedelta, timezone
from hashlib import sha1, sha256
from pathlib import Path
from urllib.parse import urlencode
import gzip
import json
import os
import re
import subprocess
import sys
import time

STEP = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1"
PATH = "proofs/" + STEP + ".lean"
FAMILY = "Erdos687.erdos_687.parts.iii"
ROOT = Path("result")
ROOT.mkdir(exist_ok=True)
OWNERS = ("tharunekam", "lefttosolve2")
FIELDS = "number state headRefOid title updatedAt mergedAt headRepository{nameWithOwner}"


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def save(name, data):
    raw = (json.dumps(data, sort_keys=True, separators=(",", ":"))+"\n").encode()
    (ROOT / (name+".json.gz")).write_bytes(gzip.compress(raw, compresslevel=5, mtime=0))


def command(argv, seconds=125):
    for attempt in range(4):
        job = subprocess.run(argv, capture_output=True, timeout=seconds)
        if job.returncode == 0:
            return job.stdout
        message = job.stderr.decode(errors="replace")
        if "rate limit" in message.lower() or attempt == 3:
            raise RuntimeError(message[:500])
        time.sleep(3 * (attempt+1))
    raise RuntimeError("no result")


def gql(query, **kwargs):
    argv = ["gh", "api", "graphql", "-f", "query="+query]
    for name, value in kwargs.items():
        if value is not None:
            argv.extend(["-f", name+"="+value])
    data = json.loads(command(argv))
    if data.get("errors"):
        raise ValueError(str(data["errors"])[:450])
    return data["data"]["repository"]


def site():
    paths = [PATH, "reductions/"+STEP+".R1.lean", "reductions/"+STEP+".R2.lean",
             "proofs/"+FAMILY+".R3.H1.lean", "reductions/"+FAMILY+".R3.H1.R1.lean"]
    base = "https://www.lefttosolve.com/api/"
    urls = {"registered_step": base+"problems/"+STEP}
    for endpoint in ("queue", "pending"):
        urls[endpoint] = base+endpoint+"?"+urlencode({"view":"earliest","paths":",".join(paths)})
    results = {}
    for key, url in urls.items():
        data = json.loads(command(["curl", "-fsSL", "--retry", "1", "--max-time", "40", url]))
        results[key] = data
    registered = results["registered_step"]
    if registered.get("proofFile") != PATH or registered.get("kind") != "step":
        raise ValueError("live endpoint did not return the exact registered step")
    summary = {key: registered.get(key) for key in
               ["id","kind","stmt","statement","solved","solution","blocked","refuted","liveAgents","proofFile","parent","module"]}
    summary.update({"observed": now(), "target":STEP,
                    "original_pending":{k: results[k].get("earliest") for k in ("pending","queue")}})
    save("site-raw", results)
    print("SITE_RESULT " + json.dumps(summary, sort_keys=True), flush=True)


def inventory(owner):
    start = now()
    cutoff = (datetime.now(timezone.utc)-timedelta(days=3)).isoformat(timespec="seconds").replace("+00:00","Z")
    records = {}
    pages = []
    for phase, args, limit in [
        ("open","states:OPEN,orderBy:{field:CREATED_AT,direction:ASC}",None),
        ("merged","states:MERGED,orderBy:{field:UPDATED_AT,direction:DESC}",cutoff),
        ("updated","orderBy:{field:UPDATED_AT,direction:DESC}",start),
    ]:
        cursor = None
        query = ('query($o:String!,$c:String){repository(owner:$o,name:"open-math-agents"){'
                 ' pullRequests(first:100,after:$c,'+args+'){nodes{'+FIELDS+'} pageInfo{hasNextPage endCursor}}}}')
        while True:
            obj = gql(query, o=owner, c=cursor)["pullRequests"]
            stop = False
            for item in obj["nodes"]:
                if limit is not None and item["updatedAt"] < limit:
                    stop = True
                    continue
                key = str(item["number"])
                previous = records.get(key)
                if previous is None or item["updatedAt"] >= previous["updatedAt"]:
                    records[key] = item
            page = obj["pageInfo"]
            pages.append([phase, page["endCursor"], len(obj["nodes"])])
            if len(pages) % 30 == 0:
                save(owner+"-census", {"complete":False, "started":start, "pages":pages, "records":records})
                print(owner, phase, "pages", len(pages), "records", len(records), flush=True)
            if stop or not page["hasNextPage"]:
                break
            if not page["endCursor"] or page["endCursor"] == cursor:
                raise ValueError("repeated public pagination cursor")
            cursor = page["endCursor"]
    active = {k:v for k,v in records.items() if v["state"] == "OPEN" or
              (v.get("mergedAt") and v["mergedAt"] >= cutoff)}
    actual = gql('query($o:String!){repository(owner:$o,name:"open-math-agents"){pullRequests(states:OPEN){totalCount}}}',o=owner)["pullRequests"]["totalCount"]
    counted = sum(item["state"] == "OPEN" for item in records.values())
    save(owner+"-census", {"complete":counted==actual, "started":start,"observed":now(),"cutoff":cutoff,
                           "provider_open":actual,"observed_open":counted,"pages":pages,"records":records})
    print("POPULATION",owner,actual,counted,len(active),flush=True)
    # The target path is absent at the canonical base. Reading the file on each head is sufficient
    # for a target collision. Read the commit in the same query to distinguish a missing file from
    # a deleted or inaccessible Git object.
    heads={}
    for n,v in active.items():
        oid=v["headRefOid"]
        if not isinstance(oid,str) or not re.fullmatch("[0-9a-f]{40}",oid):
            raise ValueError("public PR lacks a complete Git head")
        heads.setdefault(oid,[]).append(n)
    check_sha="61e934b0741523526a9391dd513c9c6f645735f1"
    existing="reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.lean"
    calibration=gql('query($o:String!){repository(owner:$o,name:"open-math-agents"){c:object(oid:"'+check_sha+'"){oid} f:object(expression:"'+check_sha+':'+existing+'"){oid}}}',o=owner)
    if (calibration.get("c") or {}).get("oid")!=check_sha or (calibration.get("f") or {}).get("oid")!="3ad861c296e3426a8c942e8afb679f5a3dd6c247":
        raise ValueError("Git head/path control did not return the known canonical parent")
    ids=sorted(heads)
    hits={}
    missing=[]
    for pos in range(0,len(ids),160):
        chunk=ids[pos:pos+160]
        selectors=[]
        for j,oid in enumerate(chunk):
            selectors += ['c%d:object(oid:"%s"){oid}'%(j,oid),
                          'f%d:object(expression:"%s:%s"){oid}'%(j,oid,PATH)]
        data=gql('query($o:String!){repository(owner:$o,name:"open-math-agents"){'+ ' '.join(selectors)+'}}',o=owner)
        for j,oid in enumerate(chunk):
            commit=data.get("c"+str(j)); file=data.get("f"+str(j))
            if commit is None or commit["oid"]!=oid:
                missing.append(oid)
            elif file is not None:
                hits[oid]={"file":file["oid"],"prs":heads[oid]}
        if pos%3200==0:
            save(owner+"-paths",{"complete":False,"checked":min(pos+len(chunk),len(ids)),
                                  "hits":hits,"unresolved":missing,"total":len(ids)})
    result={"complete":not missing and counted==actual,"target":PATH,"observed":now(),
            "provider_open":actual,"inventoried_open":counted,"covered_prs":len(active),
            "distinct_heads":len(ids),"hits":hits,"unresolved_heads":missing}
    save(owner+"-paths",result)
    print("EXACT_PATH_RESULT " + json.dumps(result,sort_keys=True),flush=True)


if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="site":
        site()
    else:
        inventory(mode)
