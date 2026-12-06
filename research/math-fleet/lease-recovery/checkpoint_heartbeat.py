"""Record the W160 generation-2 checkpoint and renew its live lease with the published planner."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path.cwd()
OUT = ROOT / "result"
OUT.mkdir(exist_ok=True)
OPS = "agent-operations"
LEGACY = "math-fleet-control"
FILE = "research/agent-operations/CONTROL.json"
PRIOR_FILE = "research/math-fleet/CONTROL.json"
TARGET = "lefttosolve:Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H2"
RUN = "w160-heavy-router-20261206"
WORKER = "research/math-fleet/w160"
DEST = {"commit": "2b3896b5f366d3bd1bac39322bcddbd7c96a9040", "path": "research/math-fleet/workers/w160/verification/owner-generation-2/checkpoint.json"}
DEST_BLOB = "7a2009edae2057c4fac32da7125786c9ab7c9320"
CHECKPOINT = {"commit": "256d72470d2a43af58cf27a4dc43cb46701cf9ff",
              "path": "research/math-fleet/workers/w160/vega16/ten/witness-cover-minimum.json"}
PLANNER = "03eace2012e8420453fafd4702a0f93d5927b545"

def git(directory, *args):
    return subprocess.check_output(["git","-C",directory,*args],text=True).strip()

def remote(directory, branch):
    line = git(directory,"ls-remote","--exit-code","origin","refs/heads/"+branch).split()
    assert len(line) == 2 and line[1] == "refs/heads/"+branch
    return line[0]

def refresh(directory, branch):
    git(directory,"fetch","--no-tags","--depth=1","origin","refs/heads/"+branch)
    git(directory,"checkout","--detach","FETCH_HEAD")
    return git(directory,"rev-parse","HEAD")

def obj(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

assert git("worker","rev-parse","HEAD")==DEST["commit"]
assert git("worker","rev-parse","HEAD:"+DEST["path"])==obj((Path("worker")/DEST["path"]).read_bytes())==DEST_BLOB
for attempt in range(1,5):
    current = refresh("operations",OPS)
    earlier = refresh("legacy",LEGACY)
    old = json.loads((Path("operations")/FILE).read_bytes())
    row = old["tasks"][TARGET]
    if row.get("generation")!=2 or row.get("phase")!="work" or row.get("run_id")!=RUN or row.get("checkpoint")!=CHECKPOINT or datetime.fromisoformat(row["expires_at"].replace("Z","+00:00"))<=datetime.now(timezone.utc):
        print(json.dumps({"no_change":"a different generation or checkpoint is already present","record":row}),flush=True)
        break
    assert git("operations","rev-parse","HEAD:tools/agent_claims.py") == PLANNER
    assert obj((Path("operations")/"tools/agent_claims.py").read_bytes()) == PLANNER
    now=datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00","Z")
    req={"op":"heartbeat","track":"lefttosolve","task":TARGET.split(":",1)[1],"run_id":RUN,"generation":2,"checkpoint":DEST,"now":now}
    action=OUT/"action.json"
    action.write_text(json.dumps(req,indent=2)+"\n")
    proposal_raw=subprocess.check_output(["python3","-I","operations/tools/agent_claims.py","--state","operations/"+FILE,"--action",str(action),"--head",current,"--blob",git("operations","rev-parse","HEAD:"+FILE),"--legacy-state","legacy/"+PRIOR_FILE,"--legacy-head",earlier,"--legacy-blob",git("legacy","rev-parse","HEAD:"+PRIOR_FILE)])
    (OUT/(RUN+"-proposal.json")).write_bytes(proposal_raw)
    proposal = json.loads((OUT/(RUN+"-proposal.json")).read_bytes())
    assert proposal["task"]==TARGET and proposal["expected_head"]==current and proposal["legacy_head"]==earlier
    if not proposal["changed"]:
        print(json.dumps({"no_change":proposal["status"],"expected_head":current,"legacy_head":earlier}),flush=True)
        break
    assert proposal["status"]=="heartbeat" and proposal["run_id"]==RUN and proposal["generation"]==2
    assert git("operations","rev-parse","HEAD:"+FILE)==proposal["expected_blob"]
    body=proposal["content"].encode()
    after=json.loads(body)
    assert obj(body)==proposal["new_blob"] and after["revision"]==old["revision"]+1
    new=after["tasks"][TARGET]
    desired={**row,"checkpoint":DEST,"expires_at":proposal["expires_at"]}
    assert new==desired
    assert after=={**old,"revision":old["revision"]+1,"tasks":{**old["tasks"],TARGET:desired}}
    assert datetime.fromisoformat(new["expires_at"].replace("Z","+00:00")) > datetime.now(timezone.utc)
    if remote("legacy",LEGACY)!=earlier or remote("operations",OPS)!=current:
        continue
    (Path("operations")/FILE).write_bytes(body)
    git("operations","add","--",FILE)
    assert git("operations","diff","--cached","--name-only")==FILE
    git("operations","-c","user.name=github-actions[bot]","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-m","Record the checked generation-2 Vega16 research checkpoint [skip ci]")
    commit=git("operations","rev-parse","HEAD")
    assert git("operations","rev-parse","HEAD^")==current and git("operations","rev-parse","HEAD:"+FILE)==proposal["new_blob"]
    if remote("legacy",LEGACY)!=earlier or remote("operations",OPS)!=current:
        continue
    push=subprocess.run(["git","-C","operations","push","origin","HEAD:refs/heads/"+OPS],text=True,capture_output=True)
    if push.returncode:
        if remote("operations",OPS)!=current:
            continue
        raise RuntimeError("normal guarded push was refused: "+push.stderr)
    observed=remote("operations",OPS)
    git("operations","fetch","--no-tags","origin","refs/heads/"+OPS)
    verified_head=git("operations","rev-parse","FETCH_HEAD")
    visible=json.loads(git("operations","show",verified_head+":"+FILE))["tasks"][TARGET]
    assert visible==desired
    result={"task":TARGET,"modern_parent":current,"legacy":earlier,"update":commit,
            "blob":proposal["new_blob"],"observed_head":observed,"verified_head":verified_head,"record":visible}
    (OUT/"applied.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,sort_keys=True),flush=True)
    break
else:
    raise RuntimeError("both registry heads repeatedly advanced before the guarded update")
