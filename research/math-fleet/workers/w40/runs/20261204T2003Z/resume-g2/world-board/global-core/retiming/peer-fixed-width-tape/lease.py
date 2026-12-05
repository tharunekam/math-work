"""Use the unmodified official planner and normal fast-forward Git ownership operations."""
import datetime as dt
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TARGET="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1"
OPS="agent-operations"
LEGACY="math-fleet-control"
OP_PATH="research/agent-operations/CONTROL.json"
LEGACY_PATH="research/math-fleet/CONTROL.json"
RUN="w40-fixedwidth-"+os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]

def git(*args,input=None,env=None):
    return subprocess.check_output(["git",*args],input=input,env=env,stderr=subprocess.PIPE)

def fetch():
    git("fetch","--no-tags","--depth=1","--filter=blob:none","origin",
        "+refs/heads/"+OPS+":refs/remotes/origin/"+OPS,
        "+refs/heads/"+LEGACY+":refs/remotes/origin/"+LEGACY)
    return tuple(git("rev-parse","refs/remotes/origin/"+r).decode().strip() for r in (OPS,LEGACY))

def remote_heads():
    lines=git("ls-remote","origin","refs/heads/"+OPS,"refs/heads/"+LEGACY).decode().splitlines()
    d={p:s for s,p in map(str.split,lines)}
    return tuple(d["refs/heads/"+r] for r in (OPS,LEGACY))

def run(op):
    for attempt in range(3):
        head,legacy=fetch()
        raw=git("show",head+":"+OP_PATH)
        leg=git("show",legacy+":"+LEGACY_PATH)
        record=json.loads(raw)["tasks"]["lefttosolve:"+TARGET]
        if op!="claim" and (record["run_id"]!=RUN or record["expires_at"] is None):
            print("No active lease owned by this run",flush=True);return
        now=dt.datetime.now(dt.timezone.utc)
        if op!="claim" and dt.datetime.fromisoformat(record["expires_at"])<=now:
            print("Own lease expired; no write",flush=True);return
        action={"op":op,"track":"lefttosolve","run_id":RUN,"task":TARGET,
                "now":now.isoformat().replace("+00:00","Z")}
        if op!="claim":action["generation"]=record["generation"]
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)
            (p/"CONTROL.json").write_bytes(raw)
            (p/"legacy.json").write_bytes(leg)
            (p/"agent_claims.py").write_bytes(git("show",head+":tools/agent_claims.py"))
            (p/"action.json").write_text(json.dumps(action))
            blob=git("rev-parse",head+":"+OP_PATH).decode().strip()
            lb=git("rev-parse",legacy+":"+LEGACY_PATH).decode().strip()
            cmd=[sys.executable,str(p/"agent_claims.py"),"--state",str(p/"CONTROL.json"),
                "--action",str(p/"action.json"),"--head",head,"--blob",blob,
                "--legacy-state",str(p/"legacy.json"),"--legacy-head",legacy,"--legacy-blob",lb]
            plan=json.loads(subprocess.check_output(cmd))
            print(json.dumps({k:v for k,v in plan.items() if k!="content"}),flush=True)
            if not plan["changed"]:return
            if remote_heads()!=(head,legacy):continue
            data=plan["content"].encode()
            newblob=git("hash-object","-w","--stdin",input=data).decode().strip()
            if newblob!=plan["new_blob"]:raise ValueError("Planner digest mismatch")
            env=dict(os.environ,GIT_INDEX_FILE=str(p/"index"),
                GIT_AUTHOR_NAME="github-actions[bot]",GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
                GIT_COMMITTER_NAME="github-actions[bot]",GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")
            git("read-tree",head,env=env)
            git("update-index","--add","--cacheinfo","100644,"+newblob+","+OP_PATH,env=env)
            tree=git("write-tree",env=env).decode().strip()
            commit=git("commit-tree",tree,"-p",head,"-m","W40 exact task "+op+" "+RUN,env=env).decode().strip()
            if remote_heads()!=(head,legacy):continue
            try:
                subprocess.run(["git","push","origin",commit+":refs/heads/"+OPS],check=True,timeout=90)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired):
                # A failed response may hide a successful write; always read back first.
                pass
            after,_=fetch()
            entry=json.loads(git("show",after+":"+OP_PATH))["tasks"]["lefttosolve:"+TARGET]
            if entry["generation"]==plan["generation"] and entry["run_id"]==RUN and entry["expires_at"]==plan["expires_at"]:
                print("Verified exact registry update",after,entry["generation"],flush=True);return
            if after==head:
                print("No registry write observed; leave as peer task",flush=True);return
    print("Registry moved; no unverified write or claim",flush=True)

if __name__=="__main__":
    run(sys.argv[1])
