import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.request

REPO="tharunekam/math-work"
TARGET="lefttosolve:mo-511399"
FOLDER="research/math-fleet/workers/w122/proposal-host"
PIN="542477b7681c3b2c082689038e4fd6d59bc5a66b"
CHECKSUM="553edba88110f4e28feb4c7ada79ddaecb80ef83a627436b2394984aa6c4b776"
OWNER_DIGEST="433ba23bc8f052270f892839724b36aa897a3929"

def get(url):
    req=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],"Accept":"application/vnd.github+json"})
    with urllib.request.urlopen(req,timeout=30) as f:
        return json.load(f)
def read_head(ref):
    return get("https://api.github.com/repos/"+REPO+"/git/ref/heads/"+ref)["object"]["sha"]
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def read(head,path):
    import base64
    record=get("https://api.github.com/repos/"+REPO+"/contents/"+path+"?ref="+head)
    raw=base64.b64decode(record["content"])
    if blob(raw)!=record["sha"]:raise RuntimeError("Git blob verification failed")
    return raw
def main():
    now=datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00","Z")
    op=json.loads(Path(FOLDER+"/request.json").read_text())["operation"]
    if op not in {"heartbeat","claim"}:raise RuntimeError("Unknown request")
    modern,legacy="agent-operations","math-fleet-control"
    h,l=read_head(modern),read_head(legacy)
    planner=read(read_head("main"),"tools/agent_claims.py")
    if blob(planner)!=PIN or hashlib.sha256(planner).hexdigest()!=CHECKSUM:raise RuntimeError("Planner identity changed")
    raw=read(h,"research/agent-operations/CONTROL.json")
    previous=read(l,"research/math-fleet/CONTROL.json")
    old=json.loads(raw)["tasks"][TARGET]
    owner=old["run_id"]
    if not owner or hashlib.sha1(owner.encode()).hexdigest()!=OWNER_DIGEST or old["phase"]!="work":
        print("W122_PROPOSAL unavailable");return
    action={"task":"mo-511399","track":"lefttosolve","run_id":owner,"op":op,"now":now}
    if op=="heartbeat":action["generation"]=10
    elif old["generation"]!=9 or old["expires_at"]>now:
        print("W122_PROPOSAL unavailable");return
    with tempfile.TemporaryDirectory() as fold:
        root=Path(fold)
        for name,data in [("agent_claims.py",planner),("modern.json",raw),("legacy.json",previous),("action.json",json.dumps(action).encode())]:
            (root/name).write_bytes(data)
        result=subprocess.run([sys.executable,"-I","agent_claims.py","--state","modern.json","--action","action.json","--head",h,"--blob",blob(raw),"--legacy-state","legacy.json","--legacy-head",l,"--legacy-blob",blob(previous)],cwd=root,env={},stdin=subprocess.DEVNULL,capture_output=True,timeout=20)
        if result.returncode:
            print("W122_PROPOSAL unavailable");return
        plan=json.loads(result.stdout)
    if plan.get("status")!=op or not plan.get("changed") or read_head(modern)!=h or read_head(legacy)!=l:
        print("W122_PROPOSAL unavailable");return
    safe=dict(expected=h,legacy=l,blob=blob(raw),digest=plan["new_blob"],now=now,expires=plan["expires_at"])
    print("W122_PROPOSAL "+json.dumps(safe,separators=(",",":")))
if __name__=="__main__":main()
