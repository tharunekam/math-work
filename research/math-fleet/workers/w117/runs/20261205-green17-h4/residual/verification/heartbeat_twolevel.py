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
if entry["run_id"]!=run or entry["generation"]!=3 or entry["phase"]!="work" or not entry["expires_at"] or dt.datetime.fromisoformat(entry["expires_at"])<=now:
    print("No heartbeat: canonical owner, generation or expiry changed",json.dumps(entry),flush=True)
    raise SystemExit(1)
with tempfile.TemporaryDirectory() as tmp:
    fn=pathlib.Path(tmp)/"planner.py"; fn.write_bytes(src)
    plan=runpy.run_path(str(fn))["plan"]
    checkpoint={"commit":"1ae2fd0dd4e77704bb63551f7f00abbbf94e5bde","path":"research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/verification/twolevel-kernel-inputs.json"}
    act=dict(op="heartbeat",track="lefttosolve",task=task,run_id=run,generation=3,checkpoint=checkpoint,now=dt.datetime.now(dt.timezone.utc).isoformat())
    proposal=plan(raw,act,head,blob,legacy_raw=lraw,legacy_head=legacy,legacy_blob=lb)
    print("HEARTBEAT",json.dumps({k:v for k,v in proposal.items() if k!="content"}),flush=True)
    assert proposal["changed"] and proposal["status"]=="heartbeat"
    os.environ["GIT_INDEX_FILE"]=str(pathlib.Path(tmp)/"index")
    new=git("hash-object","-w","--stdin",input=proposal["content"].encode()).decode().strip()
    assert new==proposal["new_blob"]
    git("read-tree",head)
    git("update-index","--add","--cacheinfo","100644,"+new+","+path)
    tree=oid("write-tree")
    commit=oid("-c","user.name=Math Fleet W117","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit-tree",tree,"-p",head,"-m","Checkpoint W117 two-level independently replayed proof slices")
    def remote(branch):
        return oid("ls-remote","origin","refs/heads/"+branch).split()[0]
    if remote("math-fleet-control")!=legacy or remote("agent-operations")!=head:
        raise SystemExit("Registry moved; no write")
    git("push","origin",commit+":refs/heads/agent-operations")
    print("HEARTBEAT_PUSH",commit,remote("agent-operations"),flush=True)
    git("fetch","--no-tags","--depth=1","origin","refs/heads/agent-operations")
    actual=json.loads(git("show","FETCH_HEAD:"+path))["tasks"]["lefttosolve:"+task]
    print("READBACK",json.dumps(actual),flush=True)
    assert actual["run_id"]==run and actual["generation"]==3 and actual["checkpoint"]==checkpoint
