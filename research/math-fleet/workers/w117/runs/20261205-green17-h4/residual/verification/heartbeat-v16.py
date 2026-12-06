"""Canonical original-planner heartbeat for the source-bound V16 compact proofs."""
import datetime as dt, hashlib, json, os, pathlib, runpy, subprocess, tempfile
def git(*args, input=None):
    return subprocess.check_output(["git", *args], input=input)
def oid(*args):
    return git(*args).decode().strip()
branches=("main","agent-operations","math-fleet-control")
git("fetch","--no-tags","--depth=1","--filter=blob:none","origin",*["refs/heads/"+b+":refs/w117-parent/"+b for b in branches])
def snap(branch,path):
    head=oid("rev-parse","refs/w117-parent/"+branch)
    blob=oid("rev-parse",head+":"+path)
    raw=git("cat-file","blob",blob)
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==blob
    return head,blob,raw
path="research/agent-operations/CONTROL.json"
head,blob,raw=snap("agent-operations",path)
legacy,lb,lraw=snap("math-fleet-control","research/math-fleet/CONTROL.json")
source,sb,src=snap("main","tools/agent_claims.py")
print("canonical planner",source,sb,flush=True)
task="Green14.W_3_17.R1.H1.R1.H4"
run="green17-h4-cont-3a5d"
entry=json.loads(raw)["tasks"]["lefttosolve:"+task]
now=dt.datetime.now(dt.timezone.utc)
if entry["run_id"]!=run or entry["generation"]<4 or entry["phase"]!="work":
    raise SystemExit("Canonical owner/phase changed; no write: "+json.dumps(entry))
checkpoint={"commit":"1d000725d64d679c484b08ac10bc70132b25e65f","path":"research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/verification/composition/accepted-candidate-581.json"}
if entry["generation"]!=7 or entry["checkpoint"]!={"commit":"7956ea0b67f21b6cc056fe07d5822eba90d96cf8","path":"research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/verification/v10-kernels/replay-manifest.json"}:
    raise SystemExit("A newer checkpoint or generation is already present; no competing write: "+json.dumps(entry))
git("fetch","--no-tags","--depth=1","origin",checkpoint["commit"])
git("cat-file","-e",checkpoint["commit"]+":"+checkpoint["path"])
with tempfile.TemporaryDirectory() as tmp:
    fn=pathlib.Path(tmp)/"planner.py"; fn.write_bytes(src)
    plan=runpy.run_path(str(fn))["plan"]
    def action(op,**extra):
        return dict(op=op,track="lefttosolve",task=task,run_id=run,now=dt.datetime.now(dt.timezone.utc).isoformat(),**extra)
    def propose(raw,head,blob,act):
        return plan(raw,act,head,blob,legacy_raw=lraw,legacy_head=legacy,legacy_blob=lb)
    os.environ["GIT_INDEX_FILE"]=str(pathlib.Path(tmp)/"index")
    def build(parent,proposal,message):
        content=proposal["content"].encode()
        new=git("hash-object","-w","--stdin",input=content).decode().strip()
        assert new==proposal["new_blob"]
        git("read-tree",parent)
        git("update-index","--add","--cacheinfo","100644,"+new+","+path)
        tree=oid("write-tree")
        return oid("-c","user.name=Math Fleet W117","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit-tree",tree,"-p",parent,"-m",message)
    cur,curblob,curraw,generation=head,blob,raw,entry["generation"]
    if not entry["expires_at"] or dt.datetime.fromisoformat(entry["expires_at"])<=now:
        first=propose(raw,head,blob,action("claim"))
        print("CLAIM",json.dumps({k:v for k,v in first.items() if k!="content"}),flush=True)
        assert first["changed"] and first["status"]=="claim" and first["run_id"]==run and first["generation"]==generation+1
        cur=build(head,first,"Reclaim same W117 research lane through original planner")
        curraw=first["content"].encode();curblob=first["new_blob"];generation=first["generation"]
    second=propose(curraw,cur,curblob,action("heartbeat",generation=generation,checkpoint=checkpoint))
    print("HEARTBEAT",json.dumps({k:v for k,v in second.items() if k!="content"}),flush=True)
    assert second["changed"] and second["status"]=="heartbeat"
    final=build(cur,second,"Checkpoint W117 48 compact original-CNF terminal refutations and exact 581-component candidate union")
    def remote(branch):
        return oid("ls-remote","origin","refs/heads/"+branch).split()[0]
    if remote("math-fleet-control")!=legacy or remote("agent-operations")!=head:
        raise SystemExit("Registry moved; no write")
    subprocess.run(["git","push","origin",final+":refs/heads/agent-operations"],check=True)
    git("fetch","--no-tags","--depth=1","origin","refs/heads/agent-operations")
    actual=json.loads(git("show","FETCH_HEAD:"+path))["tasks"]["lefttosolve:"+task]
    print("READBACK",json.dumps(actual),flush=True)
    assert actual["run_id"]==run and actual["generation"]==generation and actual["checkpoint"]==checkpoint
