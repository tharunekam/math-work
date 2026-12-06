"""Audit open PR files changed since the production mirror snapshot for the six checked W402 files."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

UPSTREAM = "https://api.github.com/repos/lefttosolve2/open-math-agents/"
def instant(value):
    return datetime.fromisoformat(value.replace("Z","+00:00"))
def github(path):
    headers={"Accept":"application/vnd.github+json","User-Agent":"bounded-graph-publication-readback"}
    token=os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"]="Bearer "+token
    with urlopen(Request(UPSTREAM+path,headers=headers),timeout=35) as response:
        return json.load(response)

def pages(route, params):
    page=1
    while True:
        batch=github(route+"?"+urlencode({**params,"per_page":100,"page":page}))
        if not isinstance(batch,list):
            raise ValueError("the GitHub response was not a page of records")
        yield batch
        if len(batch)<100:
            return
        page+=1

def audit(guard, result):
    paths={row["path"] for row in guard["files"]}
    if len(paths)!=6 or set(result["paths"])!=paths:
        raise ValueError("the original site read covered different paths")
    signed=result["signed_actual"]
    pending=result["pr_actual"]
    cutoff=pending.get("asOf") or pending.get("as_of")
    if not cutoff or not isinstance(signed.get("earliest"),dict) or not isinstance(pending.get("earliest"),dict):
        raise ValueError("missing original filing maps or public mirror snapshot time")
    if signed.get("enabled") is not True or signed.get("live") is not True or pending.get("live") is False:
        raise ValueError("the provider identifies the snapshot as stale")
    listed_from=pending.get("listedFrom") or cutoff
    if instant(listed_from)>instant(cutoff):
        raise ValueError("the source mirror enumeration began after publication")
    signing_time=signed.get("asOf") or signed.get("as_of") or result["as_of"]
    if instant(signing_time)<instant("2026-12-06T14:35:00Z"):
        raise ValueError("the signed map predates enrollment of the final four files")
    original={name:{p:v for p,v in view["earliest"].items() if p in paths}
              for name,view in (("signed",signed),("pending",pending))}
    candidates={}
    for batch in pages("pulls",{"state":"open","base":"main","sort":"updated","direction":"desc"}):
        for pr in batch:
            if instant(pr["updated_at"])>=instant(listed_from):
                candidates[pr["number"]]=pr
        if not batch or instant(batch[-1]["updated_at"])<instant(listed_from):
            break
    def file_matches(pr):
        touches=[]
        count=0
        for batch in pages("pulls/"+str(pr["number"])+"/files",{}):
            count+=len(batch)
            touches.extend({k:f.get(k) for k in ("filename","previous_filename","status","sha")}
                           for f in batch if f["filename"] in paths or f.get("previous_filename") in paths)
            if count>=3000 and len(batch)==100:
                raise ValueError("changed files hit the GitHub listing cap on PR "+str(pr["number"]))
        return {"number":pr["number"],"head":pr["head"]["sha"],"updated_at":pr["updated_at"],
                "files_checked":count,"touches":touches}
    with ThreadPoolExecutor(max_workers=6) as pool:
        updated=list(pool.map(file_matches,candidates.values()))
    return {"site_observed_at":result["as_of"],"mirror_as_of":cutoff,"mirror_listed_from":listed_from,"site_matches":original,
            "github_observed_at":datetime.now(timezone.utc).isoformat(),"pulls":updated,
            "overlap":any(original.values()) or any(pr["touches"] for pr in updated)}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("preflight",type=Path)
    parser.add_argument("provider_readback",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    report=audit(json.loads(args.preflight.read_bytes()),json.loads(args.provider_readback.read_bytes()))
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print(json.dumps({"checked_pulls":len(report["pulls"]),"overlap":report["overlap"]}))
