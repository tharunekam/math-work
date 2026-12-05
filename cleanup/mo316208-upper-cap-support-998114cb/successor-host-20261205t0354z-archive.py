"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="d4e9600b469f7a89fe6145367a1621503e5e62cb"
PARENT="455f0fe42f771346f2d11a813d2212f51acd53c3"
OLD_CHECKPOINT={"commit":"d4e9600b469f7a89fe6145367a1621503e5e62cb","path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t0350z/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261205t0354z-archive"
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

import zipfile, io, urllib.error
VERIFIER="786a30f64ac887799233654585a973505e09f08c"
ARTIFACT=15900740920
ZIP_SHA="60235894eb1638189b2efcbe5b71c940cfb602bcbfc561a79c6d86d8350f9ed5"
VERDICT_SHA="457eeeae04e6e58a949e4dadad0ec0a3dfa11c17c28bdc7d979f639a16d5dcd9"
def sha(b): return hashlib.sha256(b).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def download_zip():
    req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(ARTIFACT)+"/zip",headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json","User-Agent":RUN})
    try:
        with urllib.request.build_opener(NoRedirect()).open(req,timeout=30) as r: return r.read()
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        url=e.headers["Location"]; assert url.startswith("https://")
        with urllib.request.urlopen(url,timeout=30) as r: return r.read()
with tempfile.TemporaryDirectory() as work:
    tmp=pathlib.Path(work);opsdir=tmp/"ops";research=tmp/"research";init(opsdir);init(research)
    planner,_=read("tools/agent_claims.py","6b9a57eb1c1f236914ecd67be8c672faafaf0282","64238cfd456f6017c3e78dbf0747b44ac0cb435d")
    (tmp/"agent_claims.py").write_bytes(planner)
    print("PLANNER_SHA256="+sha(planner),flush=True)
    git(research,"fetch","--no-tags","--depth=1","origin","refs/heads/"+OLD_BRANCH)
    assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==BASE
    git(research,"checkout","--detach",BASE)
    git(research,"fetch","--no-tags","--depth=1","origin","refs/heads/verification/mo316208-c90-67tiles-e88d2515-20261204")
    assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==VERIFIER
    run=api("actions/runs/47445299106")
    assert run["head_sha"]==VERIFIER and run["status"]=="completed" and run["conclusion"]=="success"
    meta=api("actions/artifacts/"+str(ARTIFACT))
    assert not meta["expired"] and meta["workflow_run"]["id"]==47445299106
    raw=download_zip(); assert sha(raw)==ZIP_SHA
    z=zipfile.ZipFile(io.BytesIO(raw))
    assert len(z.namelist())==len(set(z.namelist()))==528
    checks={}
    for line in z.read("SHA256SUMS").decode().splitlines():
        h,p=line.split("  ",1)
        assert p not in checks and sha(z.read(p))==h
        checks[p]=h
    assert len(checks)==527 and set(checks)==set(z.namelist())-{"SHA256SUMS"}
    vr=z.read("research-verdict.json"); assert sha(vr)==VERDICT_SHA
    v=json.loads(vr)
    assert v["event_sha"]==VERIFIER and v["run_id"]=="47445299106"
    assert v["status"]=="research_lemma_verified" and v["research_lemma_checked"] is True
    assert v["canonical_mo316208_checked"] is False and v["publication_ready"] is False
    assert v["theorem"]=="ExactTileC90All.noEligibleDegreeCover" and v["axioms"]==["propext","Quot.sound"]
    assert v["compiled_modules"]==171 and all(x["exit"]==0 for x in v["steps"].values())
    assert sha(z.read("Audit.lean"))==v["audited_source_sha256"]
    assert b"depends on axioms: [propext, Quot.sound]" in z.read("logs/audit.stdout") and not z.read("logs/audit.stderr")
    assert len(v["inputs"])==175
    files={}
    misc={"mo316208-c90-67tiles.yml":"workflow.yml","source-manifest.json":"source-manifest.json","request.json":"request.json","verify_c90_67.py":"verify_c90_67.py"}
    for p,info in v["inputs"].items():
        name=pathlib.PurePosixPath(p).name
        member="sources/"+name if p.endswith(".lean") else misc[name]
        assert member in checks
        src=z.read(member)
        assert len(src)==info["bytes"] and sha(src)==info["sha256"] and blob(src)==info["git_blob"]
        actual=subprocess.check_output(["git","show",VERIFIER+":"+p],cwd=research,env=gitenv)
        assert actual==src
        if p.startswith(DIR): files[p]=src
    assert len([p for p in files if p.endswith(".lean")])==171
    review={"status":"artifact_and_exact_git_source_reconciled","run":47445299106,"artifact":ARTIFACT,"verifier_commit":VERIFIER,"zip_sha256":ZIP_SHA,"verdict_sha256":VERDICT_SHA,"all_527_checksums_match":True,"all_175_git_inputs_byte_match":True,"compiled_modules":171,"axioms":v["axioms"],"audit_source_sha256":v["audited_source_sha256"],"research_lemma_checked":True,"canonical_checked":False,"independent_new_kernel_execution":False}
    print("VERIFIED_ARCHIVE="+json.dumps(review),flush=True)
    generation=None; checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
        for p,data in files.items():
            dst=research/p
            if dst.exists(): assert dst.read_bytes()==data
            else: dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
        out=research/DIR/"verification-cap67"/"checked-run-47445299106"
        out.mkdir(exist_ok=False)
        (out/"artifact.zip").write_bytes(raw)
        for name in ("research-verdict.json","Audit.lean","SHA256SUMS","workflow.yml","logs/audit.stdout","logs/audit.stderr"):
            dst=out/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(z.read(name))
        (out/"claim.json").write_text(json.dumps(claim,sort_keys=True,indent=2)+"\n")
        (out/"artifact-review.json").write_text(json.dumps(review,sort_keys=True,indent=2)+"\n")
        statepath=research/DIR/"STATE.json";state=json.loads(statepath.read_text())
        assert state["canonical_statement_blob"]=="ccbeb62b02bc08dac572c0ae55fe2260a2d369db" and not state["upper_cap_found"] and not state["full_problem_solved"]
        assert not state["all_67_TGHK_kernel_checked"]
        state.update(all_67_TGHK_kernel_checked=True,all_67_TGHK_kernel_run=47445299106,all_67_TGHK_kernel_verifier_commit=VERIFIER,all_67_TGHK_kernel_artifact_sha256=ZIP_SHA,all_67_TGHK_kernel_verdict_sha256=VERDICT_SHA,all_67_TGHK_kernel_axioms=v["axioms"],latest_cap_search_checkpoint=BASE,successor_branch=BRANCH)
        state["next"]="Find a complete neutral physical upper cap. C106 core3 shift14 sink24 and core5 shift20 sink30 direct-pole searches returned UNKNOWN, not exclusions. Do not repeat unchanged runs. Consider support-filtered whole neutral pole subsets for alternate cores, enumerating exact sums via meet-in-the-middle and representing permitted subsets with table constraints or exact cover; preserve unrestricted direct equations as a control. An arity bound is only a restricted candidate model unless separately justified. The C90 all-67 theorem excludes the original-core shift0 sink10 one eligible crossing quartet plus T/G/H/K geometric tile degree covers, not other cores, additional crossing arcs, wider widths or arbitrary neutral relations. On a positive cap perform independent rational checker, all 48 paths, mixed-Q orbit export, exact complete Lean official check and review before existing publisher handoff."
        statepath.write_text(json.dumps(state,indent=2)+"\n")
        report="# Scoped research handoff: checked C90 all-67 theorem\n\nRecovered prior worker's actual Lean 4.33.1 kernel result from immutable verifier event "+VERIFIER+" (run 47445299106, artifact 15900740920). All 171 modules compiled; theorem ExactTileC90All.noEligibleDegreeCover was audited with only propext and Quot.sound. Archive SHA256 "+ZIP_SHA+"; raw verdict SHA256 "+VERDICT_SHA+". Reconciled all 527 artifact member checksums and all 175 manifest inputs against exact Git bytes. This is artifact/source review, not a new independent kernel execution or canonical checker.\n\nScope: original core C90, shift0, sink10, one eligible even-to-odd neutral crossing quartet; remaining slots covered by nonzero signed T/G/H/K tiles at arbitrary integer centers and scales. No degree cover under these assumptions; not a global cap impossibility. The canonical theorem is unresolved. Previous successor checkpoint "+BASE+" holds both C106 diagnostic UNKNOWN receipts. Next action recorded in STATE.json. W09 root, publisher and canonical upstream untouched.\n"
        (out/"REPORT.md").write_text(report)
        oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
        assert head(BRANCH)==BASE
        git(research,"add","--",DIR+"cap-review/exact67",DIR+"verification-cap67",DIR+"STATE.json")
        git(research,"commit","-q","-m","Archive exact checked all-67 C90 research lemma and artifact")
        c=git(research,"rev-parse","HEAD").stdout.strip()
        assert git(research,"rev-parse","HEAD^").stdout.strip()==BASE
        git(research,"push","origin","HEAD:refs/heads/"+BRANCH)
        assert head(BRANCH)==c
        p=str((out/"REPORT.md").relative_to(research));got,_=read(p,c);assert got==(out/"REPORT.md").read_bytes()
        checkpoint={"commit":c,"path":p}
        print("CHECKPOINT="+json.dumps(checkpoint),flush=True)
    finally:
        if generation is not None:
            print("RELEASE="+json.dumps(transition("release",checkpoint),sort_keys=True),flush=True)
