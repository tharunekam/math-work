"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="3a1413625c4656e7997bd154289983763a332654"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
OLD_CHECKPOINT={"commit":"3a1413625c4656e7997bd154289983763a332654","path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1257z/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261205t1419z-primitive-widths"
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
    if parent["checkpoint"]["commit"]!=PARENT or parent["generation"]!=17 or parent["run_id"]!="w09-20261205t1108z-adic-core-successor": raise RuntimeError("Parent owner or checkpoint moved: review before work")
    # A newly staged or queued W09 continuation is an overlapping owner even
    # before its lease CAS. Check the exact latest known parent host and refs.
    known="refs/heads/research/agent-claims-host-w09-20261205t1108z"
    remote=git(opsdir,"ls-remote","--heads","origin","refs/heads/research/agent-claims-host-w09-*","refs/heads/research/math-fleet/w09").stdout.splitlines()
    refmap=dict((ref,sha) for sha,ref in (line.split() for line in remote))
    if refmap.get(known)!="4c7526068458e96c35fbaf01b305277047e1f297" or refmap.get("refs/heads/research/math-fleet/w09")!=PARENT or any(ref.startswith("refs/heads/research/agent-claims-host-w09-") and ref>known for ref in refmap):
        raise RuntimeError("New or changed W09 continuation ref")
    if claim:
        import urllib.parse
        runs=api("actions/runs?branch="+urllib.parse.quote(known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in runs):raise RuntimeError("Overlapping queued W09 continuation")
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


import shutil
from time import monotonic
# The already committed primitive search source is reused, unchanged.
def sha(b):return hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as work:
    tmp=pathlib.Path(work);opsdir=tmp/"ops";research=tmp/"research";init(opsdir);init(research)
    planner,_=read("tools/agent_claims.py","2bd5b4f97d2ec08313cbf3068dcb6abc0bd26133","542477b7681c3b2c082689038e4fd6d59bc5a66b")
    (tmp/"agent_claims.py").write_bytes(planner)
    print("PLANNER_SHA256="+sha(planner),flush=True)
    git(research,"fetch","--no-tags","--depth=12","origin","refs/heads/"+OLD_BRANCH)
    assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==BASE
    git(research,"checkout","--detach",BASE)
    root=research/DIR
    state=json.loads((root/"STATE.json").read_text())
    assert state["canonical_statement_blob"]=="ccbeb62b02bc08dac572c0ae55fe2260a2d369db" and not state["upper_cap_found"]
    # Full source and receipt manifest from frozen Git bytes, not a mutable checkout.
    deps={}
    for p in sorted(root.rglob("*")):
        if p.is_file() and (p.suffix in (".py",".cpp") or "receipt" in p.name or "results.json"==p.name or p.name=="large-row-attempts.json" or p.name.endswith(".md") or p.name.endswith(".json") and any(d in p.parts for d in ("allowed-upper","triage-upper","cap-prefix-review"))):
            rel=str(p.relative_to(research));raw=p.read_bytes()
            assert git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
            deps[rel]=sha(raw)
            if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
                v=json.loads(raw)
                if isinstance(v,dict):assert not v.get("exact_upper_verified",False) and not v.get("cap_full_replay",False)
    print("FROZEN_INPUTS="+str(len(deps)),flush=True)
    binary=tmp/"row_dlx"
    subprocess.run([sys.executable,"-c","import numpy, scipy; print(numpy.__version__,scipy.__version__)"],check=True,env=env)
    assert shutil.which("g++")
    subprocess.run(["g++","-O3","-std=c++17",str(root/"cap-search/row-dlx/row_dlx.cpp"),"-o",str(binary)],check=True,env=env,timeout=30)
    generation=None;checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261205t1419z"
        out.mkdir(exist_ok=False)
        (out/"claim.json").write_text(json.dumps(claim,indent=2)+"\n")
        (out/"frozen-inputs.json").write_text(json.dumps(deps,indent=2)+"\n")
        job=root/"cap-search/row-dlx/primitive_pole_mitm.py";assert job.is_file() and sha(job.read_bytes())==deps[str(job.relative_to(research))]
        shutil.copyfile(__file__,out/"guarded-runner.py")
        results=[]
        for C,s,z,core in [(98,20,30,5),(98,14,24,3),(106,20,30,5),(106,14,24,3)]:
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            assert head(BRANCH)==BASE
            # Verify all source inputs immediately before each execution.
            for rel,h in deps.items():assert sha((research/rel).read_bytes())==h
            stem=out/f"C{C}-core{core}-s{s}-z{z}"
            cmd=[sys.executable,str(job),str(C),str(s),str(z),str(core),"--out",str(stem),"--binary",str(binary)]
            started=monotonic()
            with stem.with_suffix(".stdout").open("w") as so,stem.with_suffix(".stderr").open("w") as se:
                proc=subprocess.Popen(cmd,cwd=root,env=env,stdout=so,stderr=se)
                try:
                    while proc.poll() is None:
                        try:proc.wait(timeout=12)
                        except subprocess.TimeoutExpired:
                            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
                            if monotonic()-started>150:
                                proc.kill();proc.wait();break
                finally:
                    if proc.poll() is None:proc.kill();proc.wait()
            receipt=stem.with_suffix(".receipt.json")
            row={"command":[str(x).replace(str(research)+"/","").replace(str(tmp)+"/","") for x in cmd],"exit_code":proc.returncode,"elapsed":monotonic()-started}
            if receipt.exists():
                v=json.loads(receipt.read_text());row.update({k:v.get(k) for k in ("status","rows","base_rows","all_poles_complete","rows_by_arity","exact_upper_verified","cap_full_replay","formal_exclusion")})
            else:row.update(status="INTERRUPTED_OR_ERROR_NO_RECEIPT",formal_exclusion=False,exact_upper_verified=False,cap_full_replay=False)
            results.append(row);print("RESULT="+json.dumps(row),flush=True)
            if row["cap_full_replay"]:
                q=subprocess.run([sys.executable,str(root/"cap-prefix-review/export_mixed_q.py"),str(stem.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],cwd=root,env=env,capture_output=True,text=True,timeout=50)
                (out/"export.stdout").write_text(q.stdout);(out/"export.stderr").write_text(q.stderr)
                row["export_exit"]=q.returncode
                break
            if row["exact_upper_verified"]:break
        (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
        state["latest_pole_mitm_results"]="cap-search/successor-20261205t1419z/results.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]="Inspect new widths C98/C106 and their exact completeness flags. The earlier C90 core5 exhausted its complete primitive catalogue; C90 core3 was budget-limited. These new widths preserve the mod-8 phase while adding residual slots. Do not repeat unchanged models. If a cap is found, independently verify all 48 paths and the full original with the unchanged checker; otherwise investigate adaptive primitive row generation. No truncated or budget-limited result is an unrestricted exclusion."
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report=" # New-width primitive neutral-row candidate search\n\nFrozen scoped checkpoint "+BASE+"; parent "+PARENT+". Every neutral row partitions into inclusion-minimal neutral rows: if it is not minimal, remove a nonempty proper neutral subset, and the remainder is neutral; induction on cardinality gives the partition. Subsets preserve the original slot disjointness and forest property, so a complete primitive catalogue suffices for physical cap construction. The expanded exact integer MITM enumerates both directions; on complete poles it retains only inclusion-minimal rows and checks exact decomposition of every raw neutral mask and of prior compatible rows. On truncated poles it retains all discovered compatible rows and the old library. Rational checks validate every retained row, and four independent rational Cartesian-product controls compare the primitive sets. The existing rollback DLX chooses the least-supported remaining slot and checks physical acyclicity. No formal exclusion follows from any solver status in this packet. Exact candidate and 48-case replay, if present, are retained; no canonical proof/checker acceptance or publication is asserted.\n\nResults: \n\n"+json.dumps(results,indent=2)+"\n\nNext: "+state["next"]+"\n"
        (out/"REPORT.md").write_text(report)
        oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
        assert head(BRANCH)==BASE
        manifest={str(p.relative_to(research)):sha(p.read_bytes()) for p in sorted(out.rglob("*")) if p.is_file()}
        (out/"MANIFEST.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
        git(research,"add","--",str(out.relative_to(research)),DIR+"STATE.json")
        git(research,"commit","-q","-m","Exact primitive cap catalogues at new widths C98 and C106")
        c=git(research,"rev-parse","HEAD").stdout.strip()
        assert git(research,"rev-parse","HEAD^").stdout.strip()==BASE
        git(research,"push","origin","HEAD:refs/heads/"+BRANCH)
        assert head(BRANCH)==c
        git(research,"fetch","--no-tags","--depth=1","origin","refs/heads/"+BRANCH)
        assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==c
        for rel,h in manifest.items():
            assert git(research,"rev-parse",c+":"+rel).stdout.strip()==blob((research/rel).read_bytes()) and sha((research/rel).read_bytes())==h
        p=str((out/"REPORT.md").relative_to(research));got,_=read(p,c);assert got==(out/"REPORT.md").read_bytes()
        checkpoint={"commit":c,"path":p};print("CHECKPOINT="+json.dumps(checkpoint),flush=True)
    finally:
        if generation is not None:print("RELEASE="+json.dumps(transition("release",checkpoint),sort_keys=True),flush=True)
