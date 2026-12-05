"""Use the original operations planner and an atomic non-force Git publication."""
import datetime as dt, hashlib, json, os, pathlib, runpy, subprocess, tempfile
def git(*args, input=None):
    return subprocess.check_output(["git", *args], input=input)
def oid(*args):
    return git(*args).decode().strip()
branches=("main","agent-operations","math-fleet-control")
git("fetch","--no-tags","--depth=1","--filter=blob:none","origin",*["refs/heads/"+b+":refs/fleet-lookahead/"+b for b in branches])
def snap(branch,path):
    head=oid("rev-parse","refs/fleet-lookahead/"+branch)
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
if entry["run_id"]!=run or entry["generation"]!=3 or entry["phase"]!="work" or (entry["expires_at"] and dt.datetime.fromisoformat(entry["expires_at"])>now):
    print("No claim: canonical owner or phase has changed",json.dumps(entry),flush=True)
    raise SystemExit(1)
with tempfile.TemporaryDirectory() as tmp:
    fn=pathlib.Path(tmp)/"planner.py"; fn.write_bytes(src)
    plan=runpy.run_path(str(fn))["plan"]
    def action(op,**extra):
        return dict(op=op,track="lefttosolve",task=task,run_id=run,now=dt.datetime.now(dt.timezone.utc).isoformat(),**extra)
    def propose(raw,head,blob,act):
        return plan(raw,act,head,blob,legacy_raw=lraw,legacy_head=legacy,legacy_blob=lb)
    first=propose(raw,head,blob,action("claim"))
    print("CLAIM",json.dumps({k:v for k,v in first.items() if k!="content"}),flush=True)
    if not first["changed"] or first["status"]!="claim": raise SystemExit(0)
    assert first["generation"]==4 and first["run_id"]==run
    os.environ["GIT_INDEX_FILE"]=str(pathlib.Path(tmp)/"index")
    def build(parent,proposal,message):
        content=proposal["content"].encode()
        new=oid("hash-object","-w","--stdin") if False else git("hash-object","-w","--stdin",input=content).decode().strip()
        assert new==proposal["new_blob"]
        git("read-tree",parent)
        git("update-index","--add","--cacheinfo","100644,"+new+","+path)
        tree=oid("write-tree")
        return oid("-c","user.name=Math Fleet W117","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit-tree",tree,"-p",parent,"-m",message)
    c1=build(head,first,"Claim existing W117 Green17 H4 through canonical planner")
    checkpoint={"commit":"7a29825ba8ff9bd09f5fc758f1dfb40c4b0f4160","path":"research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/verification/twolevel-kernels/TwoLevelAssembly.receipt"}
    second=propose(first["content"].encode(),c1,first["new_blob"],action("heartbeat",generation=4,checkpoint=checkpoint))
    assert second["changed"] and second["status"]=="heartbeat"
    c2=build(c1,second,"Checkpoint accepted W117 22-leaf two-level kernel assembly")
    def remote(branch):
        return oid("ls-remote","origin","refs/heads/"+branch).split()[0]
    if remote("math-fleet-control")!=legacy or remote("agent-operations")!=head:
        print("Registry moved; no write",flush=True); raise SystemExit(0)
    result=subprocess.run(["git","push","origin",c2+":refs/heads/agent-operations"],check=False)
    observed=remote("agent-operations")
    print("CLAIM_PUSH",result.returncode,c2,observed,flush=True)
    git("fetch","--no-tags","--depth=1","origin","refs/heads/agent-operations")
    actual=json.loads(git("show","FETCH_HEAD:"+path))["tasks"]["lefttosolve:"+task]
    print("READBACK",json.dumps(actual),flush=True)
    if actual["run_id"]!=run or actual["generation"]!=4 or actual["checkpoint"]!=checkpoint:
        raise SystemExit("No confirmed ownership; no retry")
