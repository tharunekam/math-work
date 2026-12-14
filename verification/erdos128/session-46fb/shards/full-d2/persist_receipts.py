#!/usr/bin/env python3
"""Persist original same-run raw receipt ZIPs to owned Git paths.

Only receipt/failure artifacts are saved. Large object artifacts are excluded.
The original GitHub ZIP digest, byte count and run/control/attempt identity are
checked before ordinary rebase/push through the existing session publisher.
This archival action does not confer a theorem or stock verdict.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import urllib.request

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bundles import CONTROL,WORKFLOW,HARNESS,github_identity,require,binding
from download_bundles import response_for
sys.path.insert(0,str(HARNESS))
from remote_publish import publish,git,BRANCH,SESSION
from common import write_json,utc

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--repository",type=Path,required=True);a=p.parse_args()
    repo=a.repository.resolve();identity=github_identity()
    require(os.environ.get("GITHUB_ACTIONS")=="true" and os.environ.get("GITHUB_REPOSITORY")=="tharunekam/math-work",
            "Owned GitHub Actions archival only")
    require(git(repo,"rev-parse","HEAD").stdout.decode().strip()==identity["control_commit"],"Control checkout differs")
    prefix="https://api.github.com/repos/tharunekam/math-work"
    def get(path):
        req=urllib.request.Request(prefix+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],
            "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
        with urllib.request.urlopen(req,timeout=60) as response:
            raw=response.read(8*1024*1024+1)
        require(len(raw)<=8*1024*1024,"GitHub metadata bound");return json.loads(raw)
    run=get("/actions/runs/"+identity["run_id"])
    require(run["head_sha"]==identity["control_commit"] and str(run["run_attempt"])==identity["run_attempt"] and
            run["path"].split("@")[0]==WORKFLOW,"Original workflow run differs")
    listing=get("/actions/runs/"+identity["run_id"]+"/artifacts?per_page=100")
    require(listing["total_count"]<=100,"Artifact pagination exceeds fixed workflow bound")
    suffix="-"+identity["run_id"]+"-"+identity["run_attempt"]
    allowed=re.compile(r"e12846fulld2-(?:(?:receipt|failure)-s(?:0[0-9]|1[0-9]|2[0-3])|final-receipt|final-failure)"+
                       re.escape(suffix))
    selected={}
    for item in listing["artifacts"]:
        if not allowed.fullmatch(item["name"]):continue
        require(item["name"] not in selected and item["expired"] is False,"Duplicate or expired raw artifact")
        require(0<item["size_in_bytes"]<100_000_000 and
                re.fullmatch(r"sha256:[a-f0-9]{64}",item.get("digest","")),"Raw artifact size/digest invalid")
        require(str(item["workflow_run"]["id"])==identity["run_id"] and
                item["workflow_run"]["head_sha"]==identity["control_commit"],"Raw artifact belongs to another run")
        selected[item["name"]]=item
    require(selected,"No raw receipt/failure artifact is available to preserve")
    rel=CONTROL+"/receipts/"+identity["run_id"]+"-"+identity["run_attempt"];out=repo/rel
    require(not out.exists() and not out.is_symlink(),"Refuse to overwrite an archive")
    require(out.resolve().is_relative_to(repo),"Archive path escapes checkout")
    cursor=repo
    for part in Path(rel).parts:
        cursor=cursor/part;require(not cursor.is_symlink(),"Archive path contains a symlink")
    out.mkdir(parents=True)
    saved=[]
    for name,item in sorted(selected.items()):
        dest=out/(name+".zip");h=hashlib.sha256();size=0
        url=prefix+"/actions/artifacts/"+str(int(item["id"]))+"/zip"
        with response_for(url,os.environ["GH_TOKEN"]) as response,dest.open("xb") as stream:
            for chunk in iter(lambda:response.read(1024*1024),b""):
                size+=len(chunk);require(size<100_000_000,"Raw archive byte budget")
                h.update(chunk);stream.write(chunk)
        require(size==item["size_in_bytes"] and "sha256:"+h.hexdigest()==item["digest"],"Original raw ZIP differs")
        saved.append({"path":str(dest.relative_to(repo)),**binding(dest),"artifact":item})
    metadata={"schema_version":1,"kind":"E128_D2_FULL_DURABLE_RAW_RECEIPTS","identity":identity,
        "archived_at_utc":utc(),"run":run,"raw_artifacts":saved,"objects_artifacts_archived":False,
        "archiver":binding(Path(__file__)),"publisher":binding(HARNESS/"remote_publish.py"),
        "mathematical_acceptance_inferred":False,"registered_stock_verdict":None}
    write_json(out/"archive-index.json",metadata)
    git(repo,"config","user.name","tharunekam")
    git(repo,"config","user.email","tharunekam@users.noreply.github.com")
    git(repo,"checkout","-b","full-d2-receipts-"+identity["run_id"]+"-"+identity["run_attempt"])
    paths=[x["path"] for x in saved]+[rel+"/archive-index.json"]
    require(all(x.startswith(CONTROL+"/receipts/") for x in paths),"Archive publication escaped owned scope")
    publish(repo,paths,"checkpoint: archive full D2 raw shard and final receipts")
    print(json.dumps({"status":"DURABLE_RAW_RECEIPTS_PUBLISHED","artifacts":len(saved),"scope":rel,
                      "registered_stock_verdict":None}))

if __name__=="__main__":main()

