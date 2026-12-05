"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="36bf8d0eeec351682dd6aed00ca858fadb0a4430"
PARENT="455f0fe42f771346f2d11a813d2212f51acd53c3"
OLD_CHECKPOINT={"commit":"d1aaa8ceef0064c166e2e329c14a6535b20c767a","path":"cleanup/mo316208-upper-cap-support-998114cb/CONSTRUCTION.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-e88d2515-20261204"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261205t0350z"
KEY="cleanup:mo316208-upper-cap-support-998114cb"
OPS="research/agent-operations/CONTROL.json"
LEGACY="research/math-fleet/CONTROL.json"
DIR="cleanup/mo316208-upper-cap-support-998114cb/"
TOKEN=os.environ["GH_AUTH_TOKEN"]
env={k:v for k,v in os.environ.items() if k not in ("GH_AUTH_TOKEN","GITHUB_TOKEN") and not k.startswith("GIT_CONFIG_")}
gitenv=dict(env,GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",GIT_CONFIG_VALUE_0="AUTHORIZATION: basic "+base64.b64encode(("x-access-token:"+TOKEN).encode()).decode(),GIT_TERMINAL_PROMPT="0")
def api(path):
    req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/"+path,headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json","User-Agent":RUN})
    with urllib.request.urlopen(req,timeout=25) as resp: return json.load(resp)
def head(branch): return api("git/ref/heads/"+branch)["object"]["sha"]
def blob(raw): return hashlib.sha1(("blob %d\0"%len(raw)).encode()+raw).hexdigest()
def read(path,commit,expected=None):
    j=api("contents/"+path+"?ref="+commit)
    raw=base64.b64decode(j["content"])
    assert blob(raw)==j["sha"] and (expected is None or j["sha"]==expected)
    return raw,j["sha"]
def live(rec,now):
    e=rec.get("expires_at")
    return e is not None and dt.datetime.fromisoformat(e)>now
def git(cwd,*args,check=True):
    return subprocess.run(["git",*args],cwd=cwd,env=gitenv,check=check,capture_output=True,text=True)
def init(cwd):
    cwd.mkdir()
    git(cwd,"init","-q")
    git(cwd,"remote","add","origin","https://github.com/"+REPO+".git")
    git(cwd,"config","user.name","github-actions[bot]")
    git(cwd,"config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
def current():
    oh,lh=head("agent-operations"),head("math-fleet-control")
    a,ab=read(OPS,oh); b,bb=read(LEGACY,lh)
    return oh,lh,a,ab,b,bb
def guard(ops,legacy,now,claim):
    for k,r in ops["tasks"].items():
        if "316208" in k and k!=KEY and live(r,now):
            raise RuntimeError("Overlapping live modern owner "+k)
    target=legacy["targets"]["mo-316208"]
    for r in (target.get("lease") or {},legacy["workers"]["w09"].get("lease") or {}):
        if live(r,now): raise RuntimeError("Overlapping legacy lease")
    if (target.get("publish_intent") or {}).get("state")=="authorized":
        raise RuntimeError("Live legacy publication intent")
    parent=ops["tasks"]["lefttosolve:mo-316208"]
    if parent["checkpoint"]["commit"]!=PARENT: raise RuntimeError("Parent checkpoint moved: review before work")
    record=ops["tasks"][KEY]
    if claim:
        if live(record,now) or record["checkpoint"]!=OLD_CHECKPOINT:
            raise RuntimeError("Scoped live owner or different checkpoint")
        if head(OLD_BRANCH)!=BASE: raise RuntimeError("Source branch moved")
    else:
        if record["run_id"]!=RUN or record["generation"]!=generation or not live(record,now):
            raise RuntimeError("Successor fence lost")
def transition(op,checkpoint=None):
    global generation
    for attempt in range(5):
        oh,lh,raw,ab,legacyraw,bb=current()
        before=json.loads(raw); legacy=json.loads(legacyraw)
        now=dt.datetime.now(dt.UTC)
        if op=="release":
            rec=before["tasks"][KEY]
            if rec["run_id"]==RUN and rec["generation"]==generation and rec["expires_at"] is None and rec["checkpoint"]==checkpoint:
                return {"already_released":True,"record":rec,"observed_head":oh}
            # Release only our own live fence, even if another lane unexpectedly acquired ownership.
            assert rec["run_id"]==RUN and rec["generation"]==generation and live(rec,now)
        else: guard(before,legacy,now,op=="claim")
        action={"op":op,"track":"cleanup","task":KEY.split(":",1)[1],"run_id":RUN,"now":now.isoformat()}
        if op!="claim": action["generation"]=generation
        if checkpoint: action["checkpoint"]=checkpoint
        (tmp/"ops.json").write_bytes(raw)
        (tmp/"legacy.json").write_bytes(legacyraw)
        (tmp/"action.json").write_text(json.dumps(action))
        proposal=subprocess.check_output([sys.executable,str(tmp/"agent_claims.py"),"--state",str(tmp/"ops.json"),"--action",str(tmp/"action.json"),"--head",oh,"--blob",ab,"--legacy-state",str(tmp/"legacy.json"),"--legacy-head",lh,"--legacy-blob",bb],env=env)
        p=json.loads(proposal)
        assert p["changed"] and p["status"]==op and p["task"]==KEY and p["run_id"]==RUN and p["expected_head"]==oh and p["expected_blob"]==ab
        content=p["content"].encode(); assert blob(content)==p["new_blob"]
        after=json.loads(content); rec=after["tasks"][KEY]; old=before["tasks"][KEY]
        assert rec["generation"]==p["generation"] and rec["run_id"]==RUN
        assert after["revision"]==before["revision"]+1
        if op=="claim": assert rec["generation"]==old["generation"]+1 and rec["phase"]==old["phase"]=="work" and rec["checkpoint"]==old["checkpoint"]
        else: assert rec["generation"]==generation and rec["checkpoint"]==checkpoint and rec["expires_at"] is None
        before.pop("revision");after.pop("revision");before["tasks"].pop(KEY);after["tasks"].pop(KEY);assert before==after
        git(opsdir,"fetch","--no-tags","--depth=1","origin","refs/heads/agent-operations")
        if git(opsdir,"rev-parse","FETCH_HEAD").stdout.strip()!=oh: continue
        git(opsdir,"checkout","--detach","-f",oh)
        assert (opsdir/OPS).read_bytes()==raw
        (opsdir/OPS).write_bytes(content)
        git(opsdir,"add","--",OPS);git(opsdir,"commit","-q","-m",RUN+" "+op)
        sha=git(opsdir,"rev-parse","HEAD").stdout.strip()
        assert git(opsdir,"rev-parse","HEAD^").stdout.strip()==oh
        if head("agent-operations")!=oh or head("math-fleet-control")!=lh: continue
        if op=="claim" and head(OLD_BRANCH)!=BASE: raise RuntimeError("Source branch moved before claim")
        push=git(opsdir,"push","origin","HEAD:refs/heads/agent-operations",check=False)
        observed=head("agent-operations")
        got,_=read(OPS,observed); actual=json.loads(got)["tasks"][KEY]
        if actual==rec:
            assert api("git/commits/"+sha)["parents"][0]["sha"]==oh
            generation=rec["generation"]
            receipt={"operation":op,"commit":sha,"observed_head":observed,"previous_head":oh,"previous_blob":ab,"legacy_head":lh,"legacy_blob":bb,"new_blob":p["new_blob"],"proposal_sha256":hashlib.sha256(proposal).hexdigest(),"record":rec}
            print("TRANSITION="+json.dumps(receipt,sort_keys=True),flush=True)
            return receipt
        if push.returncode==0 or observed==oh: raise RuntimeError("CAS write not verified; stop")
    raise RuntimeError("Fresh exact CAS attempts conflicted")
with tempfile.TemporaryDirectory() as work:
    tmp=pathlib.Path(work);opsdir=tmp/"ops";research=tmp/"research";init(opsdir);init(research)
    planner,_=read("tools/agent_claims.py","6b9a57eb1c1f236914ecd67be8c672faafaf0282","64238cfd456f6017c3e78dbf0747b44ac0cb435d")
    (tmp/"agent_claims.py").write_bytes(planner)
    print("PLANNER_SHA256="+hashlib.sha256(planner).hexdigest(),flush=True)
    git(research,"fetch","--no-tags","--depth=1","origin","refs/heads/"+OLD_BRANCH)
    assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==BASE
    git(research,"checkout","--detach",BASE)
    cwd=research/DIR
    # Source and engine availability must be checked before claiming or computation.
    model=cwd/"cap-search/symmetric_cap_search.py"
    gitsha=git(research,"rev-parse",BASE+":"+DIR+"cap-search/symmetric_cap_search.py").stdout.strip()
    assert blob(model.read_bytes())==gitsha
    pre=subprocess.run([sys.executable,"-c","import ortools,numpy,scipy,os; assert ortools.__version__=='9.15.6755'; print(ortools.__version__,numpy.__version__,scipy.__version__,os.cpu_count())"],env=env,check=True,capture_output=True,text=True)
    print("ENGINE="+pre.stdout.strip(),flush=True)
    generation=None; checkpoint=OLD_CHECKPOINT; claim=None
    try:
        claim=transition("claim")
        # Recheck modern and legacy overlap and own fence before every job.
        out=cwd/"cap-search"/"successor-20261205t0350z"
        out.mkdir()
        (out/"claim.json").write_text(json.dumps(claim,indent=2,sort_keys=True)+"\n")
        (out/"execution.json").write_text(json.dumps({"source_commit":BASE,"model_git_blob":gitsha,"model_sha256":hashlib.sha256(model.read_bytes()).hexdigest(),"python":sys.version,"engine_preflight":pre.stdout.strip(),"parent_checkpoint":PARENT,"run_id":RUN,"branch":BRANCH},indent=2)+"\n")
        statuses=[]
        for C,s,z,core,seed in ((106,14,24,3,9501),(106,20,30,5,9502)):
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            prefix=out/f"C{C}-core{core}-s{s}-z{z}"
            command=[sys.executable,str(model),str(C),str(s),str(z),"--core-id",str(core),"--seconds","55","--workers","2","--seed",str(seed),"--output",str(prefix)]
            try:
                p=subprocess.run(command,env=env,cwd=cwd,capture_output=True,text=True,timeout=105)
                prefix.with_suffix(".stdout").write_text(p.stdout);prefix.with_suffix(".stderr").write_text(p.stderr)
                rpath=prefix.with_suffix(".receipt.json")
                r=json.loads(rpath.read_bytes()) if rpath.exists() else {}
                statuses.append({"command":[str(x).replace(str(research)+"/","") for x in command],"exit_code":p.returncode,"status":r.get("status"),"error":r.get("error"),"exact_upper_verified":r.get("exact_upper_verified",False),"cap_full_replay":r.get("cap_full_replay",False),"formal_exclusion":False})
                if r.get("cap_full_replay"):
                    exp=subprocess.run([sys.executable,str(cwd/"cap-prefix-review/export_mixed_q.py"),str(prefix.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],env=env,cwd=cwd,capture_output=True,text=True,timeout=45)
                    (out/"exporter.stdout").write_text(exp.stdout);(out/"exporter.stderr").write_text(exp.stderr)
                    statuses[-1]["exporter_exit_code"]=exp.returncode
                    break
                if r.get("exact_upper_verified"): break
            except subprocess.TimeoutExpired as e:
                prefix.with_suffix(".stdout").write_bytes(e.stdout or b"");prefix.with_suffix(".stderr").write_bytes(e.stderr or b"")
                statuses.append({"status":"EXTERNAL_TIMEOUT","formal_exclusion":False})
            (out/"results.json").write_text(json.dumps(statuses,indent=2)+"\n")
        (out/"results.json").write_text(json.dumps(statuses,indent=2)+"\n")
        report="# Scoped MO316208 successor checkpoint\n\nFrozen source: "+BASE+". Parent checkpoint: "+PARENT+".\n\nThe distinct jobs use alternate corrections 3 and 5 at width106 with the reviewed direct-pole and physical-circuit symmetry model, not the prior original-core width90/110 neutral-row search or the earlier restricted C90 core3 job. The actual results are in results.json and the native receipts. UNKNOWN, INFEASIBLE, interruption and timeout are diagnostic only. No new formal exclusion follows. If exact_upper_verified is true, retain its rationally checked physical cap and obtain lower witnesses if the map is not archived. If cap_full_replay is true, the exporter is attempted on the actual 48 paths; a complete candidate still requires the stock checker, exact-byte independent review and original publisher. Otherwise continue with structural freedom in core choices and exact cover/charge analysis, not an identical retry. The root, publisher and canonical submission were not changed.\n\nSuccessor branch: "+BRANCH+".\n"
        (out/"REPORT.md").write_text(report)
        oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
        git(research,"add","--",str(out.relative_to(research)))
        git(research,"commit","-q","-m","Checkpoint guarded alternate-core exact-pole candidate searches")
        sha=git(research,"rev-parse","HEAD").stdout.strip()
        # A fresh branch must not replace an existing successor. Nonforced creation is checked before push and readback.
        p=git(research,"ls-remote","--heads","origin","refs/heads/"+BRANCH)
        assert not p.stdout.strip()
        git(research,"push","origin","HEAD:refs/heads/"+BRANCH)
        assert head(BRANCH)==sha
        raw,_=read(str((out/"REPORT.md").relative_to(research)),sha);assert raw==(out/"REPORT.md").read_bytes()
        checkpoint={"commit":sha,"path":str((out/"REPORT.md").relative_to(research))}
        print("CHECKPOINT="+json.dumps(checkpoint),flush=True)
    finally:
        if generation is not None:
            print("RELEASE="+json.dumps(transition("release",checkpoint),sort_keys=True),flush=True)
