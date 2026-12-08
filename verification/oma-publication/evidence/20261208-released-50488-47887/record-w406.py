"""Use the released original W406 intake and canonical registry planner; this worker never signs a proof."""
import datetime as dt,hashlib,importlib.util,json,pathlib,subprocess,sys,time,urllib.parse,urllib.request
ROOT=pathlib.Path.cwd()
WORK=ROOT/"registry"
TRACK="cleanup"; TASK="reconcile.w406.original-publisher.after-50488"; RUN="releasecheck-w406-after-50488-20261208"
CHECK={"commit":"c309687568c7e6f8940748e9d498be47e570d28a","path":"verification/oma-publication/evidence/20261208-released-50488-47887/w406-original-publisher.json"}
STATE=pathlib.Path("research/agent-operations/CONTROL.json")
out=ROOT/"observed";out.mkdir(exist_ok=True)
plan_file=ROOT/"planner"/"tools"/"agent_claims.py"
spec=importlib.util.spec_from_file_location("agent_claims",plan_file);planner=importlib.util.module_from_spec(spec);spec.loader.exec_module(planner)
packet=json.loads((ROOT/"packet"/CHECK["path"]).read_text())
rows=packet["files"]
assert len(rows)==3 and all(r["author_worker"]=="w406" for r in rows)
raw_ready=json.loads((ROOT/"planner"/"verification/oma-publication/ready.json").read_bytes())
for row in rows:
    item,=[r for r in raw_ready["files"] if r["path"]==row["path"]]
    assert all(item[k]==row[k] for k in ("sha256","blob","receipt","receipt_sha256","prerequisite_blob","source_commit"))
    src=(ROOT/"planner"/row["source"]).read_bytes();assert hashlib.sha256(src).hexdigest()==row["sha256"]
    rec=(ROOT/"planner"/row["receipt"]).read_bytes();assert hashlib.sha256(rec).hexdigest()==row["receipt_sha256"]
    v=json.loads(rec);assert v["verdict"]=="accepted" and v["ok"] is True and not v["errors"]
def git(*args,check=True):
    return subprocess.run(["git","-C",str(WORK),*args],text=True,capture_output=True,timeout=100,check=check)
def tip():
    git("fetch","--no-tags","origin","+refs/heads/agent-operations:refs/remotes/origin/agent-operations")
    return git("rev-parse","refs/remotes/origin/agent-operations").stdout.strip()
def public(path,kind,n,author=None):
    params={"paths":path,"view":"earliest"}
    if author:params["by"]=author
    args=urllib.parse.urlencode(params)
    req=urllib.request.Request("https://lefttosolve.com/api/"+kind+"?"+args,headers={"Accept":"application/json","User-Agent":"open-math-agents-original-publisher-handoff/1"})
    with urllib.request.urlopen(req,timeout=25) as reply:raw=reply.read()
    (out/f"{n}-{kind}-{author or 'all'}.json").write_bytes(raw);value=json.loads(raw)
    print("W406_FIRST_PARTY_EXACT",path,kind,author,json.dumps(value),flush=True)
    assert isinstance(value["earliest"],dict)
    return value["earliest"].get(path)
views=[]
for n,row in enumerate(rows):
    signed=public(row["path"],"queue",n)
    canonical=public(row["path"],"pending",n,"lefttosolve2")
    own=public(row["path"],"pending",n,"tharunekam")
    pending=canonical or own
    views.append({"path":row["path"],"signed":signed,"pending":pending})
print("W406_ORIGINAL_THREE_VIEWS",json.dumps(views),flush=True)
(out/"priority.json").write_text(json.dumps(views,indent=2)+"\n")
if all(v["signed"] or v["pending"] for v in views):
    print("W406_ORIGINAL_HANDOFF: all three paths already have a first public filing; preserve each original")
    sys.exit(0)
git("config","user.name","github-actions[bot]")
git("config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
key=TRACK+":"+TASK
for trial in range(14):
    head=tip();git("checkout","--detach","-f",head)
    raw=(WORK/STATE).read_bytes();state=json.loads(raw)
    now=dt.datetime.now(dt.timezone.utc)
    for k,v in state["tasks"].items():
        if k==key or not k.startswith("cleanup:"):continue
        fields=(k+" "+str(v.get("run_id",""))).lower()
        if "w406" in fields and "50488" in fields and ("publish" in fields or "release" in fields):
            if v.get("phase") in {"ready","submitted","complete"} or planner.live(v.get("expires_at"),now):
                print("W406_OTHER_ORIGINAL_SCOPE",k,json.dumps(v),flush=True);sys.exit(0)
    row=state["tasks"].get(key)
    if row and row.get("phase") in {"ready","submitted","complete"}:
        if row["phase"]=="ready":assert row["checkpoint"]==CHECK
        print("W406_ORIGINAL_READY_READBACK",json.dumps({"head":head,"row":row,"key":key}),flush=True);sys.exit(0)
    if row and row.get("run_id")!=RUN:
        print("W406_OTHER_OWNER",json.dumps(row),flush=True);sys.exit(0)
    operation={"op":"claim","track":TRACK,"task":TASK,"run_id":RUN,"now":now.replace(microsecond=0).isoformat()}
    if row and planner.live(row["expires_at"],now):
        operation.update(op="ready",generation=row["generation"],checkpoint=CHECK)
    blob=git("rev-parse",f"{head}:{STATE.as_posix()}").stdout.strip()
    proposal=planner.plan(raw,operation,head,blob)
    if not proposal["changed"]:raise RuntimeError("canonical planner returned "+str(proposal["status"]))
    assert proposal["expected_head"]==head and proposal["expected_blob"]==blob
    content=proposal["content"].encode();assert planner.git_blob(content)==proposal["new_blob"]
    (WORK/STATE).write_bytes(content);git("add","--",STATE.as_posix())
    git("commit","-m","W406: "+operation["op"]+" the original three accepted children after 50488 landed")
    pushed=git("push","origin","HEAD:refs/heads/agent-operations",check=False)
    if pushed.returncode:
        if tip()==head:raise RuntimeError(pushed.stderr[-400:])
        time.sleep(1)
raise TimeoutError("registry changed throughout guarded handoff")
