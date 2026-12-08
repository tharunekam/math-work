"""Check all E19 Fin-13 siblings outside the active support-12 H3 scope."""
import concurrent.futures
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import urllib.parse
import urllib.request
from datetime import datetime, timezone

BASE = "Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1"
IDS = [BASE + ".H" + str(i) for i in (1,2,4)]
OWNERS = {"user": "tharunekam", "original": "parker-spec", "adopter": "wqty123", "canonical": "lefttosolve2"}
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
READER = ROOT/"historical"/"research/math-fleet/workers/w388/publication/fresh-cash-child-scout/physical.py"
TARGETS = ["proofs/"+i+".lean" for i in IDS]+["reductions/"+i+".R"+str(j)+".lean" for i in IDS for j in range(1,5)]
parts=BASE.split(".")
ANCESTORS = ["proofs/" + ".".join(parts[:i+1]) + ".lean" for i in range(len(parts)) if parts[i].startswith("H")]
ANCESTORS.append("proofs/Erdos19.erdos_19.lean")
ALL_PATHS=sorted(set(TARGETS+ANCESTORS))

def desk_and_priority():
    urls = {}
    opts = {"view":"earliest","paths":",".join(ALL_PATHS)}
    for key,resource,params in [
        ("signed","queue",opts),("pending-other","pending",dict(opts,by="tharunekam")),
        ("pending-including-owner","pending",dict(opts,by="longvvy"))]:
        urls[key]="https://www.lefttosolve.com/api/"+resource+"?"+urllib.parse.urlencode(params)
    for i,id in enumerate(IDS):
        urls["desk-"+str(i)]="https://www.lefttosolve.com/api/problems/"+urllib.parse.quote(id)
    def read(item):
        key,url=item
        req=urllib.request.Request(url,headers={"User-Agent":"open-math-fleet-sibling-clearance"})
        with urllib.request.urlopen(req,timeout=70) as resp:
            raw=resp.read()
        res=json.loads(raw)
        stamp=datetime.now(timezone.utc).isoformat()
        if key.startswith('desk'):
            assert res.get('id')==IDS[int(key.split('-')[1])]
            report={k:res.get(k) for k in ('id','liveAgents','solved','blocked','refuted','prize')}
        else:
            assert isinstance(res.get("earliest"),dict)
            report=res
        print("ORIGINAL_PRIORITY",stamp,key,json.dumps(report),flush=True)
        (Path(key+".json")).write_bytes(raw)
        (Path(key+"-metadata.json")).write_text(json.dumps({"url":url,"observed":stamp}),encoding="utf-8")
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool: list(pool.map(read,urls.items()))

def physical(scope):
    if scope=="site":
        desk_and_priority()
        return
    m=runpy.run_path(str(READER))
    f=m["worker"] if scope=="worker" else m["recover_tree_paths"]
    g=f.__globals__
    g["SUBJECTS"]={"H"+id.split(".H")[-1]:[id] for id in IDS}
    g["PATHS"]=ALL_PATHS
    g["NEEDLES"]=[id.lower() for id in IDS]
    g["SCOPE"]=re.compile("|".join(re.escape(i) for i in IDS),re.I)
    if scope!="worker":
        g["OWNER"]=OWNERS[scope]
        if scope=="canonical":
            remote="https://github.com/lefttosolve2/open-math-agents.git"
            def only_main():
                line=subprocess.check_output(["git","ls-remote","--heads",remote,"refs/heads/main"],text=True,timeout=80)
                return {"main":line.split()[0]}
            g["branches"]=only_main
    f()
    if scope!="worker":
        data=json.loads(Path("result/complete-fork-census.json").read_text())
        hits={ref:{"head":sha,"paths":data["complete_tree_queries"][sha]}
              for ref,sha in data["fresh_refs"].items() if data["complete_tree_queries"][sha]}
        print("SIBLING_OR_ANCESTOR_PATHS",scope,json.dumps(hits,separators=(",",":")),flush=True)

if __name__=="__main__":
    if len(sys.argv)>1:
        physical(sys.argv[1])
    else:
        def run(scope):
            out=ROOT/"e19-readback"/scope
            out.mkdir(parents=True,exist_ok=True)
            subprocess.run([sys.executable,"-I",str(Path(__file__).resolve()),scope],cwd=out,check=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(run,["site","worker","canonical","user","original","adopter"]))
