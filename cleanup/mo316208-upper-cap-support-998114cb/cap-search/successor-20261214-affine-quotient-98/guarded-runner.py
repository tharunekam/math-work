"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="58b43752da35d0d70dd4817312421d42b7b7ff79"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
# Reviewed one-commit fast-forward of W09: only MO503885 acceptance/publication
# audit fields changed in STATE.json; the MO316208 checkpoint and all proof inputs
# remain pinned at PARENT. Keep the exact current branch fence independent.
W09_HEAD="29e09a853d2525b3fd034023e294cbe5d5860701"
OLD_CHECKPOINT={"commit":"58b43752da35d0d70dd4817312421d42b7b7ff79","path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261214-gf2-affine-97/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261214-affine-quotient-98"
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
    proc=subprocess.run(["git",*args],cwd=cwd,env=gitenv,check=False,capture_output=True,text=True)
    if check and proc.returncode:
        print("GIT_FAILURE="+json.dumps({"args":list(args),"status":proc.returncode,"stderr":proc.stderr[-12000:]}),flush=True)
        proc.check_returncode()
    return proc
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
    if any(ref.startswith("refs/heads/research/agent-claims-host-w09-") for ref in refmap) or refmap.get("refs/heads/research/math-fleet/w09")!=W09_HEAD:
        raise RuntimeError("New or changed W09 continuation ref")
    if claim:
        support_known="refs/heads/research/mo316208-cap-host-20261205t1419z"
        support_this="refs/heads/research/mo316208-cap-host-20261205t1549z"
        assert head(support_this.removeprefix("refs/heads/"))==os.environ["GITHUB_SHA"], "A different host source has been staged"
        support_refs=git(opsdir,"ls-remote","--heads","origin","refs/heads/research/mo316208-cap-host-*").stdout.splitlines()
        assert [ref for sha,ref in (line.split() for line in support_refs)]==[support_this]
        import urllib.parse
        earlier=api("actions/runs?branch="+urllib.parse.quote(support_known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in earlier) or not any(w["id"]==47530120342 and w["head_sha"]=="f8cd2b7a9552fac37a1fccff801dc8ee2f90173f" and w["conclusion"]=="success" for w in earlier):raise RuntimeError("Retired support host terminal evidence changed")
        own_runs=api("actions/runs?branch="+urllib.parse.quote(support_this.removeprefix("refs/heads/"),safe="")+"&per_page=100")["workflow_runs"]
        if any(w["status"]!="completed" and str(w["id"])!=os.environ["GITHUB_RUN_ID"] for w in own_runs):
            raise RuntimeError("Overlapping same-host continuation")
        if not any(w["id"]==49197056267 and w["head_sha"]=="b446a7a491c825b5774b29ddb96271c2e1daf5b0" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Predecessor terminal evidence changed")
        if not any(w["id"]==49204106515 and w["head_sha"]=="d8daf790172b13a857067830d7d89d9f43b57f46" and w["status"]=="completed" and w["conclusion"]=="failure" for w in own_runs):raise RuntimeError("Generation 85 terminal evidence changed")
        if not any(w["id"]==49211062225 and w["head_sha"]=="a401bf63f4ee6bf9d2d889099431579f3a14e71c" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 86 terminal evidence changed")
        if not any(w["id"]==49218119747 and w["head_sha"]=="38c7c3aa91df7ee19936d44691047e770b2b21b4" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 87 terminal evidence changed")
        if not any(w["id"]==49225864841 and w["head_sha"]=="945f2127fcb3c615675fb1c03b8c1c234fd22123" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 88 terminal evidence changed")
        if not any(w["id"]==49233813583 and w["head_sha"]=="5235379d6999165a29ff60a68fef81c54837a4ec" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 89 terminal evidence changed")
        if not any(w["id"]==49242699758 and w["head_sha"]=="c99b65635e5afcddaad123a4b6a879347b62bdff" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 90 terminal evidence changed")
        if not any(w["id"]==49252285322 and w["head_sha"]=="4fd1f719e30501e73e2081f39c89e70254f44aca" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 91 terminal evidence changed")
        if not any(w["id"]==49263292249 and w["head_sha"]=="f60c8d83867339aac532cca7a25d0761f34c38e6" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 92 terminal evidence changed")
        if not any(w["id"]==49274302081 and w["head_sha"]=="25f990eb2680a137c4883e6b10de4bdd9e7d04d0" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 93 terminal evidence changed")
        if not any(w["id"]==49285865171 and w["head_sha"]=="ce3d58e1ba397dee209a564d52d4f5ecfcc2b73a" and w["status"]=="completed" and w["conclusion"]=="failure" for w in own_runs):raise RuntimeError("Generation 94 terminal evidence changed")
        if not any(w["id"]==49306926220 and w["head_sha"]=="74057a88782f0c1bf31f6b511497e9684df6e0e1" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 95 terminal evidence changed")
        if not any(w["id"]==49320147755 and w["head_sha"]=="1f01f48efeb66f4ed79403a3b9ce66db2d7b46c0" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 96 terminal evidence changed")
        if not any(w["id"]==49346275460 and w["head_sha"]=="e72a9cd813ee8a500d0fa47c802acefc9d5c1ce9" and w["status"]=="completed" and w["conclusion"]=="failure" for w in own_runs):raise RuntimeError("Preclaim failed attempt terminal evidence changed")
        if not any(w["id"]==49358952926 and w["head_sha"]=="800938dd2b52a7d5a32817a5a5a8a9f3269fec09" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 97 terminal evidence changed")
        runs=api("actions/runs?branch="+urllib.parse.quote(known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in runs) or not any(w["id"]==47513069389 and w["head_sha"]=="4c7526068458e96c35fbaf01b305277047e1f297" and w["conclusion"]=="success" for w in runs):raise RuntimeError("Retired parent host terminal evidence changed")
    record=ops["tasks"][KEY]
    if claim:
        if live(record,now) or record["expires_at"] is not None or record["generation"]!=97 or record["run_id"]!="mo316208-cap-auto-20261214-gf2-affine-97-preflight-recovery" or record["checkpoint"]!=OLD_CHECKPOINT:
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
        elif op=="release": assert rec["generation"]==generation and rec["checkpoint"]==checkpoint and rec["expires_at"] is None
        elif op=="heartbeat": assert rec["generation"]==generation and rec["checkpoint"]==old["checkpoint"] and live(rec,now)
        else: raise RuntimeError("unsupported transition")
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
        # A successful fast-forward can briefly precede the contents/ref
        # read replica. Retry readback only; never resend a successful push.
        if push.returncode==0 and actual!=rec:
            import time
            for _ in range(5):
                if actual!=old:break
                time.sleep(1)
                observed=head("agent-operations")
                got,_=read(OPS,observed);actual=json.loads(got)["tasks"][KEY]
                if actual==rec:break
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
    current_planner,_=read("tools/agent_claims.py",head("main"),"542477b7681c3b2c082689038e4fd6d59bc5a66b")
    assert current_planner==planner, "Current planner changed"
    (tmp/"agent_claims.py").write_bytes(planner)
    print("PLANNER_SHA256="+sha(planner),flush=True)
    git(research,"fetch","--no-tags","--depth=512","origin","refs/heads/"+OLD_BRANCH)
    assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==BASE
    git(research,"checkout","--detach",BASE)
    git(research,"merge-base","--is-ancestor","f17518687fe76be12f8fdac5279572f541abf5ce",BASE)
    history=git(research,"log","--reverse","--format=%H %s","--name-status","f17518687fe76be12f8fdac5279572f541abf5ce.."+BASE).stdout
    root=research/DIR
    state=json.loads((root/"STATE.json").read_text())
    assert state["canonical_statement_blob"]=="ccbeb62b02bc08dac572c0ae55fe2260a2d369db" and not state["upper_cap_found"]
    # Full source and receipt manifest from frozen Git bytes, not a mutable checkout.
    deps={}
    prior_model_hashes=set()
    def objects(v):
        if isinstance(v,dict):
            yield v
            for w in v.values():yield from objects(w)
        elif isinstance(v,list):
            for w in v:yield from objects(w)
    for p in sorted(root.rglob("*")):
        if p.is_file() and (p.suffix in (".py",".cpp") or "receipt" in p.name or "results.json"==p.name or p.name in ("large-row-attempts.json","residual-support.json","MANIFEST.json","PACKED.json","controls.json","frozen-inputs.json") or p.name.endswith(".selected.json") or p.name.endswith(".md") or p.name.endswith(".json") and any(d in p.parts for d in ("allowed-upper","triage-upper","cap-prefix-review"))):
            rel=str(p.relative_to(research));raw=p.read_bytes()
            assert git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
            deps[rel]=sha(raw)
            if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
                v=json.loads(raw)
                for rec in objects(v):
                    assert not rec.get("exact_upper_verified",False) and not rec.get("cap_full_replay",False)
                    for key in ("model_sha256","model_proto_sha256","relaxed_model_sha256","repair_model_sha256","local_repair_model_sha256","forest_model_sha256"):
                        h=rec.get(key)
                        if isinstance(h,str):prior_model_hashes.add(h)
    print("FROZEN_INPUTS="+str(len(deps)),flush=True)
    # Reconcile the two latest actual unfixed solver receipts and exact model bytes.
    failed=root/"cap-search/successor-20261209t1812z"
    previous_results=json.loads((failed/"results.json").read_text())
    assert len(previous_results)==2
    for r in previous_results:
        assert r["mask"]==0 and r["status"]=="UNKNOWN"
        stem=failed/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert sha(stem.with_suffix(".pb").read_bytes())==r["model_sha256"]
        assert sha(stem.with_suffix(".model.json").read_bytes())==r["model_description_sha256"]
        assert sha(stem.with_suffix(".pruning.json").read_bytes())==r["pruning_sha256"]
        assert sha(stem.with_suffix(".row-channels.json").read_bytes())==r["channel_sha256"]
        assert sha(stem.with_suffix(".conditional-hall.json").read_bytes())==r["conditional_hall_sha256"]
        assert sha((failed/"guarded-runner.py").read_bytes())==r["source_sha256"]
        assert not r["exact_upper_verified"] and not r["cap_full_replay"]
    # Reconcile generation 20 actual build-failure receipts, not solver outcomes.
    failed_pair=root/"cap-search/successor-20261209t2319z"
    failed_results=json.loads((failed_pair/"results.json").read_text())
    assert len(failed_results)==2
    for r in failed_results:
        stem=failed_pair/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["failure_stage"]=="build" and r["error"]=="TypeError: \'set\' object is not callable"
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        assert sha((failed_pair/"guarded-runner.py").read_bytes())==r["source_sha256"]=="842260aebf799073b76749d128ce0959861ed8b99f79619dfadf183b5da8405d"
        assert "support=supported(list(by.values()),m)" in stem.with_suffix(".exception.txt").read_text()
    repaired=root/"cap-search/successor-20261210-pair-support-repair-21"
    repaired_results=json.loads((repaired/"results.json").read_text())
    assert len(repaired_results)==2
    for r in repaired_results:
        stem=repaired/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((repaired/"guarded-runner.py").read_bytes())==r["source_sha256"]=="9cb1369396ae9b833231fbf50da7288c706936554d33a09870d105af072a5c8b"
        assert r["model_sha256"] in prior_model_hashes
    latest=root/"cap-search"/"successor-20261210-arc-incompatibility-22"
    latest_results=json.loads((latest/"results.json").read_text())
    assert len(latest_results)==2
    for r in latest_results:
        stem=latest/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest/"guarded-runner.py").read_bytes())==r["source_sha256"]=="fc2145ae9948cd0f9998787a87362fb4fec4430965134ded75d88231863cdb05"
        assert r["model_sha256"] in prior_model_hashes
    # Actual generation 23 receipts, pinned before any new claim or solve.
    latest23=root/"cap-search"/"successor-20261210-conditional-modular-23"
    latest_results=json.loads((latest23/"results.json").read_text())
    assert len(latest_results)==2
    for r in latest_results:
        stem=latest23/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest23/"guarded-runner.py").read_bytes())==r["source_sha256"]=="d291f0334a16090a9f9f430d6864d10927ce9371caacc07ae37bb1390c37f691"
        assert r["model_sha256"] in prior_model_hashes
    # Reconcile generation 24: no new cuts and deliberately no repeated solve.
    latest24=root/"cap-search"/"successor-20261210-conditional-degree-24"
    latest_results=json.loads((latest24/"results.json").read_text())
    assert len(latest_results)==2
    for r in latest_results:
        stem=latest24/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="NO_NEW_CONDITIONAL_DEGREE_CUTS_NOT_SOLVED" and r["conditional_degree_candidates"]==r["conditional_degree_unary"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest24/"guarded-runner.py").read_bytes())==r["source_sha256"]=="94827afc443a6194c1537b9e1fcdfabdfad3443d34aaf6afedf885e6464b8102"
        assert r["model_sha256"] in prior_model_hashes
    # Read and reconcile the actual predecessor receipts and every bound model artifact before claiming.
    latest25=root/"cap-search"/"successor-20261210-conditional-propagation-25"
    latest_results=json.loads((latest25/"results.json").read_text())
    assert len(latest_results)==2 and {r["C"] for r in latest_results}=={106,110}
    for r in latest_results:
        stem=latest25/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest25/"guarded-runner.py").read_bytes())==r["source_sha256"]=="9f8f5ed60ebc167b909363a33b13db646df765df4fa52f75a57d509890f20137"
        assert r["model_sha256"] in prior_model_hashes
    latest26=root/"cap-search"/"successor-20261210-bidirectional-propagation-26"
    latest_results=json.loads((latest26/"results.json").read_text())
    assert len(latest_results)==2 and {r["C"] for r in latest_results}=={106,110}
    for r in latest_results:
        stem=latest26/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="NO_NEW_BIDIRECTIONAL_PROPAGATION_CUTS_NOT_SOLVED"
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest26/"guarded-runner.py").read_bytes())==r["source_sha256"]=="e327894e9b999b23a9e4855ff72a4733a076d83e925d984aa0077e6900ff892d"
        assert r["model_sha256"] in prior_model_hashes
    # Reconcile generation 27 actual candidate receipts and byte-bound artifacts.
    latest27=root/"cap-search"/"successor-20261210-whole-row-propagation-27"
    latest_results=json.loads((latest27/"results.json").read_text())
    assert len(latest_results)==2 and {r["C"] for r in latest_results}=={106,110}
    previous_by_width={r["C"]:r for r in latest_results}
    for r in latest_results:
        stem=latest27/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256"),(".whole-row-propagation.json","whole_row_propagation_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest27/"guarded-runner.py").read_bytes())==r["source_sha256"]=="cbe5b6740f4256f9cc8fee86c328ee4e0f96d45109f67a13097b6a926e2880e1"
        assert r["model_sha256"] in prior_model_hashes
    # Reconcile generation 28 receipts and exact source/model/cut bytes before claiming.
    latest28=root/"cap-search"/"successor-20261210-row-intersection-matching-28"
    last28=json.loads((latest28/"results.json").read_text())
    assert len(last28)==2 and {r["C"] for r in last28}=={106,110}
    matching_by_width={r["C"]:r for r in last28}
    for r in last28:
        stem=latest28/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256"),(".whole-row-propagation.json","whole_row_propagation_sha256"),(".row-intersection-matching.json","row_intersection_matching_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest28/"guarded-runner.py").read_bytes())==r["source_sha256"]=="35a04797a65b364f45e66c2e54efc439d4271115ff99b9ee1cf161a4b6e5e04f"
        assert r["model_sha256"] in prior_model_hashes
    # Reconcile generation 29 receipts and exact source/model/cut bytes before claiming.
    latest29=root/"cap-search"/"successor-20261210-fallback-row-modular-29"
    last29=json.loads((latest29/"results.json").read_text())
    assert len(last29)==2 and {r["C"] for r in last29}=={106,110}
    modular_by_width={r["C"]:r for r in last29}
    for r in last29:
        stem=latest29/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256"),(".whole-row-propagation.json","whole_row_propagation_sha256"),(".row-intersection-matching.json","row_intersection_matching_sha256"),(".fallback-row-modular.json","fallback_row_modular_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest29/"guarded-runner.py").read_bytes())==r["source_sha256"]=="8832d455aec6de77d4a84fb3f2efa7915c33c29c34bc59494b62356b79e5aa6d"
        assert r["model_sha256"] in prior_model_hashes
    # Reconcile generation 30 receipts and exact source/model/cut bytes before claiming.
    latest30=root/"cap-search"/"successor-20261210-exact-residual-support-30"
    last30=json.loads((latest30/"results.json").read_text())
    assert len(last30)==2 and {r["C"] for r in last30}=={106,110}
    exact_by_width={r["C"]:r for r in last30}
    for r in last30:
        stem=latest30/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256"),(".whole-row-propagation.json","whole_row_propagation_sha256"),(".row-intersection-matching.json","row_intersection_matching_sha256"),(".fallback-row-modular.json","fallback_row_modular_sha256"),(".exact-residual-support.json","exact_residual_support_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest30/"guarded-runner.py").read_bytes())==r["source_sha256"]=="7a57a2b8b904c14ad624e900384adc428fb2554862acb6efed1c7edee1fc7244"
        assert r["model_sha256"] in prior_model_hashes
    # Reconcile generation 31 receipts and exact source/model/cut bytes before claiming.
    latest31=root/"cap-search"/"successor-20261210-coupled-fallback-support-31"
    last31=json.loads((latest31/"results.json").read_text())
    assert len(last31)==2 and {r["C"] for r in last31}=={106,110}
    coupled_by_width={r["C"]:r for r in last31}
    for r in last31:
        stem=latest31/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256"),(".whole-row-propagation.json","whole_row_propagation_sha256"),(".row-intersection-matching.json","row_intersection_matching_sha256"),(".fallback-row-modular.json","fallback_row_modular_sha256"),(".exact-residual-support.json","exact_residual_support_sha256"),(".coupled-fallback-support.json","coupled_fallback_support_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest31/"guarded-runner.py").read_bytes())==r["source_sha256"]=="ecd38b38dd508a25615101ae2513f3cea399b423d4bbbe81a1cde86af6008fd7"
        assert r["model_sha256"] in prior_model_hashes
    # Reconcile generation 32 receipts and exact source/model/cut bytes before claiming.
    latest32=root/"cap-search"/"successor-20261210-mitm-coupled-32"
    last32=json.loads((latest32/"results.json").read_text())
    assert len(last32)==2 and {r["C"] for r in last32}=={106,110}
    wide_by_width={r["C"]:r for r in last32}
    for r in last32:
        stem=latest32/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256"),(".whole-row-propagation.json","whole_row_propagation_sha256"),(".row-intersection-matching.json","row_intersection_matching_sha256"),(".fallback-row-modular.json","fallback_row_modular_sha256"),(".exact-residual-support.json","exact_residual_support_sha256"),(".coupled-fallback-support.json","coupled_fallback_support_sha256"),(".mitm-coupled-support.json","mitm_coupled_support_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest32/"guarded-runner.py").read_bytes())==r["source_sha256"]=="e2b297ebfcfc64248c540699c68b44324f0d89bbf3ce35cbb30e92a2c913c87f"
        assert r["model_sha256"] in prior_model_hashes
    # Generation 33 actual candidate receipts, exact source and all cut/model bytes.
    latest33=root/"cap-search"/"successor-20261210-diverse-row-support-33"
    last33=json.loads((latest33/"results.json").read_text())
    assert len(last33)==2 and {r["C"] for r in last33}=={106,110}
    diverse_by_width={r["C"]:r for r in last33}
    for r in last33:
        stem=latest33/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["mask"]==0
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256"),(".conditional-hall.json","conditional_hall_sha256"),(".pair-support.json","pair_support_sha256"),(".arc-pair-cuts.json","arc_pair_cuts_sha256"),(".conditional-modular.json","conditional_modular_sha256"),(".conditional-degree.json","conditional_degree_sha256"),(".conditional-propagation.json","conditional_propagation_sha256"),(".bidirectional-propagation.json","bidirectional_propagation_sha256"),(".whole-row-propagation.json","whole_row_propagation_sha256"),(".row-intersection-matching.json","row_intersection_matching_sha256"),(".fallback-row-modular.json","fallback_row_modular_sha256"),(".exact-residual-support.json","exact_residual_support_sha256"),(".coupled-fallback-support.json","coupled_fallback_support_sha256"),(".mitm-coupled-support.json","mitm_coupled_support_sha256"),(".diverse-row-support.json","diverse_row_support_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest33/"guarded-runner.py").read_bytes())==r["source_sha256"]=="e5b1d40310f61cb472e8dfea92150a04e34ffe31004d84904b8b28b47ca3e8e8"
        assert r["model_sha256"] in prior_model_hashes
    # Pin actual generation 34 receipts and both relaxed incumbent vectors before work.
    latest34=root/"cap-search"/"successor-20261210-pole-relax-repair-34"
    last34=json.loads((latest34/"results.json").read_text())
    assert len(last34)==2 and {r["C"] for r in last34}=={106,110}
    local_by_width={r["C"]:r for r in last34}
    for r in last34:
        stem=latest34/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]==r["repair_status"]=="UNKNOWN" and r["relaxed_status"]=="FEASIBLE"
        assert not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".relaxed.pb","relaxed_model_sha256"),(".repair.pb","repair_model_sha256"),(".relaxed.selected.json","relaxed_selected_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest34/"guarded-runner.py").read_bytes())==r["source_sha256"]=="95c1d069e57a41094161cbc92efce426bb9bb88953e9601b61d8c5ae31f1818f"
        assert r["model_sha256"]==diverse_by_width[r["C"]]["model_sha256"]
        assert r["relaxed_bad_poles"]==({106:10,110:9}[r["C"]])
    # Reconcile both actual restricted generation 35 receipts before any new claim.
    latest35=root/"cap-search"/"successor-20261210-local-pole-repair-35"
    last35=json.loads((latest35/"results.json").read_text())
    assert len(last35)==2 and {r["C"] for r in last35}=={106,110}
    prior_local={r["C"]:r for r in last35}
    for r in last35:
        stem=latest35/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]==r["local_status"]=="INFEASIBLE" and not r["formal_exclusion"]
        assert not r["exact_upper_verified"] and not r["cap_full_replay"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".local.pb","local_repair_model_sha256"),(".local-neighborhood.json","local_neighborhood_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest35/"guarded-runner.py").read_bytes())==r["source_sha256"]=="f429f75e1cae81fed1f819c59f8501dda09a3d9229bdaa0041920f4a3020bbee"
        assert r["model_sha256"]==local_by_width[r["C"]]["model_sha256"]
    # Reconcile every diagnostic and final generation 36 model before claiming.
    latest36=root/"cap-search"/"successor-20261210-core-guided-repair-36"
    last36=json.loads((latest36/"results.json").read_text())
    assert len(last36)==2 and {r["C"] for r in last36}=={106,110}
    prior_core={r["C"]:r for r in last36}
    for r in last36:
        stem=latest36/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]==r["local_status"]=="INFEASIBLE" and not r["formal_exclusion"]
        assert not r["exact_upper_verified"] and not r["cap_full_replay"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".local.pb","local_repair_model_sha256"),(".core-repair.json","core_repair_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest36/"guarded-runner.py").read_bytes())==r["source_sha256"]=="6c9fd21f85283733e1fbb3c1e767c53e9e5cdeadd8b078c1ec740323a48b5f94"
        assert r["model_sha256"]==prior_local[r["C"]]["model_sha256"]
        attempts=json.loads(stem.with_suffix(".core-repair.json").read_text())["attempts"]
        assert len(attempts)==7 and all(a["status"]=="UNKNOWN" for a in attempts[:-1])
        for a in attempts[:-1]:
            assert sha(stem.with_suffix(f'.core-{a["attempt"]}.pb').read_bytes())==a["model_sha256"]
            prior_model_hashes.add(a["model_sha256"])
        assert attempts[-1]["model_sha256"]==r["local_repair_model_sha256"]
    # Reconcile actual generation 37 neutral forests and exact repair models before any claim.
    latest37=root/"cap-search"/"successor-20261210-neutral-forest-repair-37"
    last37=json.loads((latest37/"results.json").read_text())
    assert len(last37)==2 and {r["C"] for r in last37}=={106,110}
    prior_forest={r["C"]:r for r in last37}
    for r in last37:
        stem=latest37/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]==r["repair_status"]=="UNKNOWN" and r["forest_status"]=="FEASIBLE"
        assert r["forest_exact_verified"] and not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".forest.pb","forest_model_sha256"),(".repair.pb","repair_model_sha256"),(".forest.selected.json","forest_selected_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest37/"guarded-runner.py").read_bytes())==r["source_sha256"]=="33774814c2d9215f3eecb8274797748d7f195b878bc5430f441b7c7aaed1e9b8"
        assert r["model_sha256"]==prior_core[r["C"]]["model_sha256"]
        assert r["forest_selected"]=={106:67,110:72}[r["C"]]
    # Bind the exact last candidate receipts and every attempted local model.
    latest38=root/"cap-search"/"successor-20261210-pole-exchange-38"
    last38=json.loads((latest38/"results.json").read_text())
    assert len(last38)==2 and {r["C"] for r in last38}=={106,110}
    for r in last38:
        stem=latest38/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["repair_status"]=="SKIPPED_UNCHANGED_INCUMBENT"
        assert r["forest_exact_verified"] and not r["exact_upper_verified"] and not r["cap_full_replay"] and not r["formal_exclusion"]
        assert r["forest_selected"]==prior_forest[r["C"]]["forest_selected"]=={106:67,110:72}[r["C"]]
        assert r["forest_selected_sha256"]==prior_forest[r["C"]]["forest_selected_sha256"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".exchange.json","exchange_sha256"),(".forest.selected.json","forest_selected_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        assert sha((latest38/"guarded-runner.py").read_bytes())==r["source_sha256"]=="0783de9bd2c86429c1298cf7fe82c64d79bf8d81628cebea5243e0968d580a80"
        assert r["model_sha256"]==prior_forest[r["C"]]["model_sha256"]
        audit=json.loads(stem.with_suffix(".exchange.json").read_text())
        assert audit["original"]==audit["final"]==r["forest_selected"] and not audit["greedy"] and len(audit["attempts"])==5
        for a in audit["attempts"]:
            assert a["status"] in ("UNKNOWN","INFEASIBLE") and a["before"]==a["after"]==r["forest_selected"]
            assert sha(stem.with_suffix(f'.exchange-{a["round"]}.pb').read_bytes())==a["model_sha256"]
            prior_model_hashes.add(a["model_sha256"])
    prior_forest={r["C"]:r for r in last38}
    latest39=root/"cap-search"/"successor-20261210-multipole-exchange-39"
    last39=json.loads((latest39/"results.json").read_text())
    assert len(last39)==2 and {r["C"] for r in last39}=={106,110}
    for r in last39:
        stem=latest39/f'unfixed-C{r["C"]}-core{r["core_id"]}'
        assert json.loads(stem.with_suffix(".receipt.json").read_text())==r
        assert r["status"]=="UNKNOWN" and r["repair_status"]=="SKIPPED_UNCHANGED_INCUMBENT"
        assert r["forest_exact_verified"] and not r["exact_upper_verified"] and not r["formal_exclusion"]
        assert r["forest_selected_sha256"]==prior_forest[r["C"]]["forest_selected_sha256"]
        assert sha((latest39/"guarded-runner.py").read_bytes())==r["source_sha256"]
        for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".exchange.json","exchange_sha256"),(".forest.selected.json","forest_selected_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==r[key]
        audit=json.loads(stem.with_suffix(".exchange.json").read_text())
        assert audit["original"]==audit["final"]==r["forest_selected"] and not audit["greedy"]
    # Check every archived actual candidate receipt against immutable Git bytes
    # BEFORE claiming or invoking a solver. Reject any previously tried width,
    # or positive cap requiring integration, rather than merely changing seed.
    # Gen40 ran C118 only. Bind all of its actual artifacts and the previously
    # read 188 receipts by exact frozen hashes; C122 was staged but never built.
    latest40=root/"cap-search"/"successor-20261211-new-geometries-40"
    last40=json.loads((latest40/"results.json").read_text())
    assert len(last40)==1 and last40[0]["C"]==118
    prev40=last40[0]
    assert prev40["status"]=="UNKNOWN" and prev40["mask"]==0
    assert not prev40["exact_upper_verified"] and not prev40["cap_full_replay"] and not prev40["formal_exclusion"]
    assert prev40["model_sha256"]=="842778fb5d0cdf3b089eeddc33f7af9b72b3b4588b320bea122fe660834b9118"
    assert prev40["source_sha256"]=="32a05b17be41c02a9996a5d391cf8e5684e2554e91cf044cba1f701f29060cbb"
    assert json.loads((latest40/"unfixed-C118-core5.receipt.json").read_text())==prev40
    assert sha((latest40/"unfixed-C118-core5.pb").read_bytes())==prev40["model_sha256"]
    assert sha((latest40/"guarded-runner.py").read_bytes())==prev40["source_sha256"]
    for rel,h in json.loads((latest40/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest40/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    planned=json.loads((latest40/"domains.json").read_text())["chosen"]
    assert planned==[dict(C=118,shift=20,sink=30,core_id=5),dict(C=122,shift=14,sink=24,core_id=3)]
    assert not list(latest40.glob("unfixed-C122-*"))
    # Reconcile the completed generation 41, including all model/cut bytes.
    latest41=root/"cap-search"/"successor-20261211-c122-41"
    last41=json.loads((latest41/"results.json").read_text())
    assert len(last41)==1 and last41[0]["C"]==122
    prev41=last41[0]
    assert prev41["status"]=="UNKNOWN" and prev41["mask"]==0
    assert not prev41["exact_upper_verified"] and not prev41["cap_full_replay"] and not prev41["formal_exclusion"]
    assert prev41["model_sha256"]=="ae5cde51d990e301cb3260b6ec72654e29db3d23c5ae77442da340353cb382c5"
    assert prev41["source_sha256"]=="8547e463ee80cb3d340dcf815e6c36dcdb6f47deccc329210e3ca6bd5fe52e02"
    assert json.loads((latest41/"unfixed-C122-core3.receipt.json").read_text())==prev41
    assert sha((latest41/"unfixed-C122-core3.pb").read_bytes())==prev41["model_sha256"]
    assert sha((latest41/"guarded-runner.py").read_bytes())==prev41["source_sha256"]
    for rel,h in json.loads((latest41/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest41/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    assert json.loads((latest41/"domains.json").read_text())["chosen"]==[dict(C=122,shift=14,sink=24,core_id=3)]
    # Reconcile the actual released generation 42 and all of its frozen inputs.
    latest42=root/"cap-search"/"successor-20261211-c124-42"
    last42=json.loads((latest42/"results.json").read_text())
    assert len(last42)==1 and last42[0]["C"]==124
    prev42=last42[0]
    assert prev42["status"]=="UNKNOWN" and prev42["mask"]==0
    assert not prev42["exact_upper_verified"] and not prev42["cap_full_replay"] and not prev42["formal_exclusion"]
    assert prev42["model_sha256"]=="4c588fe1c7560a097b096ec464390284c6d92070d468185ee4bbdbf47379815f"
    assert prev42["source_sha256"]=="4e0492e31590a37fd191ba350b0a96d2eedd8a073aa3f7fc19df33d4821e2694"
    assert json.loads((latest42/"unfixed-C124-core5.receipt.json").read_text())==prev42
    assert sha((latest42/"unfixed-C124-core5.pb").read_bytes())==prev42["model_sha256"]
    assert sha((latest42/"guarded-runner.py").read_bytes())==prev42["source_sha256"]
    for rel,h in json.loads((latest42/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest42/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    assert json.loads((latest42/"domains.json").read_text())["chosen"]==[dict(C=124,shift=20,sink=30,core_id=5)]
    # Reconcile released generation 43 before the fresh claim.
    latest43=root/"cap-search"/"successor-20261211-c112-43"
    last43=json.loads((latest43/"results.json").read_text())
    assert len(last43)==1 and last43[0]["C"]==112
    prev43=last43[0]
    assert prev43["status"]=="UNKNOWN" and prev43["mask"]==0
    assert not prev43["exact_upper_verified"] and not prev43["cap_full_replay"] and not prev43["formal_exclusion"]
    assert prev43["model_sha256"]=="564514eae68bb970da9ba65c68c3aa4f0a1f3f044074172199c8409b42eed15b"
    assert prev43["source_sha256"]=="1e93535dbdc0f392405a3111a0db136ce7005d1b05a80508ba5a263231ed1545"
    assert json.loads((latest43/"unfixed-C112-core5.receipt.json").read_text())==prev43
    assert sha((latest43/"unfixed-C112-core5.pb").read_bytes())==prev43["model_sha256"]
    assert sha((latest43/"guarded-runner.py").read_bytes())==prev43["source_sha256"]
    for rel,h in json.loads((latest43/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest43/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    assert json.loads((latest43/"domains.json").read_text())["chosen"]==[dict(C=112,shift=20,sink=30,core_id=5)]
    # Reconcile the actual released generation 44, exact model and frozen source.
    latest44=root/"cap-search"/"successor-20261211-c96-44"
    last44=json.loads((latest44/"results.json").read_text())
    assert len(last44)==1 and last44[0]["C"]==96
    prev44=last44[0]
    assert prev44["status"]=="UNKNOWN" and prev44["mask"]==0
    assert not prev44["exact_upper_verified"] and not prev44["cap_full_replay"] and not prev44["formal_exclusion"]
    assert prev44["model_sha256"]=="e40cea5e7809422c70eaa6175a7d29174458731f8077a0fd0b3d297f99d91463"
    assert prev44["source_sha256"]=="7acdc7efa0c42074eec72141c9ff1274d6ad062c7596224cd1603f4388e825ff"
    assert json.loads((latest44/"unfixed-C96-core5.receipt.json").read_text())==prev44
    assert sha((latest44/"unfixed-C96-core5.pb").read_bytes())==prev44["model_sha256"]
    assert sha((latest44/"guarded-runner.py").read_bytes())==prev44["source_sha256"]
    for rel,h in json.loads((latest44/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest44/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    assert json.loads((latest44/"domains.json").read_text())["chosen"]==[dict(C=96,shift=20,sink=30,core_id=5)]
    # Bind the actual predecessor packet, including the complete enlarged row catalogue.
    latest47=root/"cap-search"/"successor-20261211-c76-degree-review-47"
    for rel,h in json.loads((latest47/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    last47=json.loads((latest47/"results.json").read_text())
    assert len(last47)==1
    prev47=last47[0]
    assert prev47==json.loads((latest47/"unfixed-C76-core5-relaxed-degree-cover.receipt.json").read_text())
    assert prev47["C"]==76 and prev47["core_id"]==5 and prev47["status"]=="EXHAUSTED" and prev47["nonempty_rows"]==3388 and prev47["leaves"]==0
    assert not prev47["exact_upper_verified"] and not prev47["cap_full_replay"] and not prev47["formal_exclusion"]
    assert sha((latest47/"guarded-runner.py").read_bytes())==prev47["source_sha256"]
    assert sha((latest47/"relaxed-neutral-rows.json").read_bytes())==prev47["complete_catalogue_sha256"]
    # Bind both actual C84 predecessor packets, preserving all prior exact inputs.
    for generation_dir,receipt_name,expected_status in (
        ("successor-20261211-c84-48","unfixed-C84-core5.receipt.json","UNKNOWN"),
        ("successor-20261211-c84-full-catalogue-49","unfixed-C84-core5-full-catalogue-cover.receipt.json","EXHAUSTED")):
        prior=root/"cap-search"/generation_dir
        for rel,h in json.loads((prior/"MANIFEST.json").read_text()).items():
            raw=(research/rel).read_bytes()
            assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
        for rel,h in json.loads((prior/"frozen-inputs.json").read_text()).items():
            assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
        previous=json.loads((prior/"results.json").read_text())
        assert len(previous)==1 and previous[0]==json.loads((prior/receipt_name).read_text())
        record=previous[0]
        assert (record["C"],record["core_id"],record["shift"],record["sink"],record["status"])==(84,5,20,30,expected_status)
        assert not record["exact_upper_verified"] and not record["cap_full_replay"] and not record["formal_exclusion"]
        assert sha((prior/"guarded-runner.py").read_bytes())==record["source_sha256"]
    assert record["nonempty_rows"]==23863 and record["leaves"]==0
    assert sha((prior/"complete-neutral-rows.json").read_bytes())==record["complete_catalogue_sha256"]
    # Reuse the exact previously UNKNOWN C126 geometry only with new, certified
    # cross-pole affine parity constraints. No unchanged search is allowed.
    fresh_widths=set()
    actual_receipts=0
    for rel,hsh in deps.items():
        p=research/rel
        if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
            raw=p.read_bytes()
            assert sha(raw)==hsh
            actual_receipts+=1
            for rec in objects(json.loads(raw)):
                assert not any(str(rec.get(k)) in {str(C) for C in fresh_widths} for k in ("C","width")), ("unexpected historical geometry overlap",rel,rec.get("C"),rec.get("width"))
                assert not rec.get("exact_upper_verified",False) and not rec.get("cap_full_replay",False)
    assert actual_receipts==308, ("Receipt census changed",actual_receipts)
    # Reproduce the successful read-only census at the identical immutable head.
    import collections
    old_history=git(research,"log","--reverse","--format=%H %s","--name-status","f17518687fe76be12f8fdac5279572f541abf5ce..accf66b5e9dae5e7c320974d7a2a0406d0aef3f1").stdout
    assert sha(old_history.encode())=="e6bba24d8487cbb55596deef29dce403b86db44c6c92a2635cec867fa6136556"
    assert git(research,"rev-parse","0faafe8d294995326fd3dae2b8d9ecc5b59e3075^").stdout.strip()=="accf66b5e9dae5e7c320974d7a2a0406d0aef3f1"
    assert git(research,"rev-parse","e51fa614b20c728b886b87ac7783d06f7b7d5b44^").stdout.strip()=="0faafe8d294995326fd3dae2b8d9ecc5b59e3075"
    assert git(research,"rev-parse","f8f76fdea6f1ae04a1ddcf6a2528b11787ad5bf7^").stdout.strip()=="e51fa614b20c728b886b87ac7783d06f7b7d5b44"
    assert git(research,"rev-parse","fea4920353100c7142c2b4cc5c78079bf4abef05^").stdout.strip()=="f8f76fdea6f1ae04a1ddcf6a2528b11787ad5bf7"
    assert git(research,"rev-parse","409e1b81fd11fd80b09f0106edcaa9369521d714^").stdout.strip()=="fea4920353100c7142c2b4cc5c78079bf4abef05"
    assert git(research,"rev-parse","b1176ef8e7acea7fed6ea407247ea660078e06ce^").stdout.strip()=="409e1b81fd11fd80b09f0106edcaa9369521d714"
    assert git(research,"rev-parse","c131aa11820aac3e9c75105a4157ad4a22e2f52c^").stdout.strip()=="b1176ef8e7acea7fed6ea407247ea660078e06ce"
    assert git(research,"rev-parse","ab4b18e658a2f878b07773ed92a4673413cd1a7a^").stdout.strip()=="c131aa11820aac3e9c75105a4157ad4a22e2f52c"
    assert git(research,"rev-parse","e825eaaae43609bf7a70cee460017d2d4a637d58^").stdout.strip()=="ab4b18e658a2f878b07773ed92a4673413cd1a7a"
    assert git(research,"rev-parse","499b561fcb22349f4e1d43ea32f58d2d06349ac5^").stdout.strip()=="e825eaaae43609bf7a70cee460017d2d4a637d58"
    # The previous host run 49346275460 failed before claim or search here.
    # Preserve the exact ancestry fence across both intervening commits.
    assert git(research,"rev-parse","1247b87e521ca4179d63b8aa86ab2027be026892^").stdout.strip()=="499b561fcb22349f4e1d43ea32f58d2d06349ac5"
    assert git(research,"rev-parse","fd9225cfcc304fefbfa4b1b2c3aaeaac71ce7ab8^").stdout.strip()=="1247b87e521ca4179d63b8aa86ab2027be026892"
    assert git(research,"rev-parse",BASE+"^").stdout.strip()=="fd9225cfcc304fefbfa4b1b2c3aaeaac71ce7ab8"
    latest85=root/"cap-search"/"successor-20261214-c92-85"
    for rel,h in json.loads((latest85/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest85/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 85 frozen input changed",rel)
    prev85=json.loads((latest85/"unfixed-C92-core5.receipt.json").read_text())
    assert json.loads((latest85/"results.json").read_text())==[prev85]
    assert (prev85["C"],prev85["shift"],prev85["sink"],prev85["core_id"],prev85["status"])==(92,20,30,5,"UNKNOWN")
    assert not prev85["exact_upper_verified"] and not prev85["cap_full_replay"] and not prev85["formal_exclusion"]
    assert sha((latest85/"guarded-runner.py").read_bytes())==prev85["source_sha256"]=="83bc896e4b47d9da1dbc8270b1698fa5b6ed73246a5e2e7b55d1863bf24335d7"
    assert sha((latest85/"unfixed-C92-core5.pb").read_bytes())==prev85["model_sha256"]
    assert sha((latest85/"unfixed-C92-core5.model.json").read_bytes())==prev85["model_description_sha256"]
    latest=root/"cap-search/successor-20261213-c96-filtered-rank-84"
    latest86=root/"cap-search"/"successor-20261214-c86-86"
    for rel,h in json.loads((latest86/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest86/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 86 frozen input changed",rel)
    prev86=json.loads((latest86/"unfixed-C86-core5.receipt.json").read_text())
    assert json.loads((latest86/"results.json").read_text())==[prev86]
    assert (prev86["C"],prev86["shift"],prev86["sink"],prev86["core_id"],prev86["status"])==(86,20,30,5,"UNKNOWN")
    assert not prev86["exact_upper_verified"] and not prev86["cap_full_replay"] and not prev86["formal_exclusion"]
    assert sha((latest86/"guarded-runner.py").read_bytes())==prev86["source_sha256"]=="e2d48bf1305ec825450d642193a30b6fd71edc3f36097bdf8b1ee38bf639cadc"
    assert sha((latest86/"unfixed-C86-core5.pb").read_bytes())==prev86["model_sha256"]=="82006e249ac0b8c8697a06010f6f9f920b54a2d99ee0f5751b7893688a5ba222"
    assert sha((latest86/"unfixed-C86-core5.model.json").read_bytes())==prev86["model_description_sha256"]
    prior_rows85=json.loads((latest85/"receipt-reconciliation.json").read_text())["rows"]
    assert len(prior_rows85)==278
    prior85={r["path"]:r for r in prior_rows85}
    prior_rows86=json.loads((latest86/"receipt-reconciliation.json").read_text())["rows"]
    prior86={r["path"]:r for r in prior_rows86}
    assert len(prior86)==280
    latest87=root/"cap-search"/"successor-20261214-c82-87"
    for rel,h in json.loads((latest87/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest87/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 87 frozen input changed",rel)
    prev87=json.loads((latest87/"unfixed-C82-core5.receipt.json").read_text())
    assert json.loads((latest87/"results.json").read_text())==[prev87]
    assert (prev87["C"],prev87["shift"],prev87["sink"],prev87["core_id"],prev87["status"])==(82,20,30,5,"INFEASIBLE")
    assert not prev87["exact_upper_verified"] and not prev87["cap_full_replay"] and not prev87["formal_exclusion"]
    assert sha((latest87/"guarded-runner.py").read_bytes())==prev87["source_sha256"]=="a8bf75520eef524723848fab77bae6ace21ed6397d2f796f0d9291a53ea717dd"
    assert sha((latest87/"unfixed-C82-core5.pb").read_bytes())==prev87["model_sha256"]=="c86bfa576debc5b79adb2a44eec2e2fc1ca84a749b43ffdb664a74cdbda30bf3"
    assert sha((latest87/"unfixed-C82-core5.model.json").read_bytes())==prev87["model_description_sha256"]
    prior_rows87=json.loads((latest87/"receipt-reconciliation.json").read_text())["rows"]
    prior87={r["path"]:r for r in prior_rows87}
    assert len(prior87)==282
    latest88=root/"cap-search"/"successor-20261214-c74-core4-88"
    for rel,h in json.loads((latest88/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest88/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 88 frozen input changed",rel)
    prev88=json.loads((latest88/"unfixed-C74-core4.receipt.json").read_text())
    assert json.loads((latest88/"results.json").read_text())==[prev88]
    assert (prev88["C"],prev88["shift"],prev88["sink"],prev88["core_id"],prev88["status"])==(74,8,2,4,"INFEASIBLE")
    assert not prev88["exact_upper_verified"] and not prev88["cap_full_replay"] and not prev88["formal_exclusion"]
    assert sha((latest88/"guarded-runner.py").read_bytes())==prev88["source_sha256"]=="f4e780b3c49c3f5e64f511414f398a69bd61aafd4034264e97ac77b89d6550e6"
    assert sha((latest88/"unfixed-C74-core4.pb").read_bytes())==prev88["model_sha256"]=="9308077532eb1e955b5df47d3b907d45ef8c022be4518f22f08cf2ea7fb86153"
    assert sha((latest88/"unfixed-C74-core4.model.json").read_bytes())==prev88["model_description_sha256"]
    prior_rows88=json.loads((latest88/"receipt-reconciliation.json").read_text())["rows"]
    prior88={r["path"]:r for r in prior_rows88}
    assert len(prior88)==284
    latest89=root/"cap-search"/"successor-20261214-c94-core4-89"
    for rel,h in json.loads((latest89/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest89/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 89 frozen input changed",rel)
    prev89=json.loads((latest89/"unfixed-C94-core4.receipt.json").read_text())
    assert json.loads((latest89/"results.json").read_text())==[prev89]
    assert (prev89["C"],prev89["shift"],prev89["sink"],prev89["core_id"],prev89["status"])==(94,8,2,4,"UNKNOWN")
    assert not prev89["exact_upper_verified"] and not prev89["cap_full_replay"] and not prev89["formal_exclusion"]
    assert sha((latest89/"guarded-runner.py").read_bytes())==prev89["source_sha256"]=="8cdde074a3b8cea93256833e0c79a2a3f92fe116e3905289dc377c5f5daa4aaf"
    assert sha((latest89/"unfixed-C94-core4.pb").read_bytes())==prev89["model_sha256"]=="3b00a2ac1d57bfb137aca4ad8d27120615b5b1d8576b08db6fbf5c9e03a95428"
    assert sha((latest89/"unfixed-C94-core4.model.json").read_bytes())==prev89["model_description_sha256"]
    prior_rows89=json.loads((latest89/"receipt-reconciliation.json").read_text())["rows"]
    prior89={r["path"]:r for r in prior_rows89}
    assert len(prior89)==286
    latest90=root/"cap-search"/"successor-20261214-c100-core2-90"
    for rel,h in json.loads((latest90/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest90/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 90 frozen input changed",rel)
    prev90=json.loads((latest90/"unfixed-C100-core2.receipt.json").read_text())
    assert json.loads((latest90/"results.json").read_text())==[prev90]
    assert (prev90["C"],prev90["shift"],prev90["sink"],prev90["core_id"],prev90["status"])==(100,32,42,2,"UNKNOWN")
    assert not prev90["exact_upper_verified"] and not prev90["cap_full_replay"] and not prev90["formal_exclusion"]
    assert sha((latest90/"guarded-runner.py").read_bytes())==prev90["source_sha256"]=="9a5a4328a0518a068cc43adc087da4f1ea6f396f5019f3c0325ed1adb6358ef3"
    assert sha((latest90/"unfixed-C100-core2.pb").read_bytes())==prev90["model_sha256"]=="35852a3e4d6a5bd7f9830c980af5f6ecb93e31339e746df399ba05c895655025"
    assert sha((latest90/"unfixed-C100-core2.model.json").read_bytes())==prev90["model_description_sha256"]
    prior_rows90=json.loads((latest90/"receipt-reconciliation.json").read_text())["rows"]
    prior90={r["path"]:r for r in prior_rows90}
    assert len(prior90)==288
    latest91=root/"cap-search"/"successor-20261214-c102-core1-91"
    for rel,h in json.loads((latest91/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest91/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 91 frozen input changed",rel)
    prev91=json.loads((latest91/"unfixed-C102-core1.receipt.json").read_text())
    assert json.loads((latest91/"results.json").read_text())==[prev91]
    assert (prev91["C"],prev91["shift"],prev91["sink"],prev91["core_id"],prev91["status"])==(102,2,12,1,"UNKNOWN")
    assert not prev91["exact_upper_verified"] and not prev91["cap_full_replay"] and not prev91["formal_exclusion"]
    assert sha((latest91/"guarded-runner.py").read_bytes())==prev91["source_sha256"]=="2ab646a927e96385425ff8be0e5216e89ab96325e5c4276030a30d4b35cd23a9"
    assert sha((latest91/"unfixed-C102-core1.pb").read_bytes())==prev91["model_sha256"]=="d7905ed250c205e63e172bdba2b55c5c335e3f2fcfc0d835beb4c160cdcdde61"
    assert sha((latest91/"unfixed-C102-core1.model.json").read_bytes())==prev91["model_description_sha256"]
    prior_rows91=json.loads((latest91/"receipt-reconciliation.json").read_text())["rows"]
    prior91={r["path"]:r for r in prior_rows91}
    assert len(prior91)==290
    latest92=root/"cap-search"/"successor-20261214-c104-core0-92"
    for rel,h in json.loads((latest92/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest92/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 92 frozen input changed",rel)
    prev92=json.loads((latest92/"unfixed-C104-core0.receipt.json").read_text())
    assert json.loads((latest92/"results.json").read_text())==[prev92]
    assert (prev92["C"],prev92["shift"],prev92["sink"],prev92["core_id"],prev92["status"])==(104,4,14,0,"UNKNOWN")
    assert not prev92["exact_upper_verified"] and not prev92["cap_full_replay"] and not prev92["formal_exclusion"]
    assert sha((latest92/"guarded-runner.py").read_bytes())==prev92["source_sha256"]=="22226b1c01ba52e1e2987cba886cc05f6ecfada87d18b14114b2de29f5e4cc79"
    assert sha((latest92/"unfixed-C104-core0.pb").read_bytes())==prev92["model_sha256"]=="f2744a502e49b20c9c3dd41457b5b20eaae72a2e72a12f833245dfa6f6d5b2eb"
    assert sha((latest92/"unfixed-C104-core0.model.json").read_bytes())==prev92["model_description_sha256"]
    prior_rows=json.loads((latest92/"receipt-reconciliation.json").read_text())["rows"]
    prior={r["path"]:r for r in prior_rows}
    assert len(prior)==292
    assert [dict(r,prior_match=prior91[r["path"]]["prior_match"]) for r in prior_rows if r["path"] in prior91]==prior_rows91
    latest93=root/"cap-search"/"successor-20261214-support-screen-93"
    for rel,h in json.loads((latest93/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest93/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 93 frozen input changed",rel)
    prev93=json.loads((latest93/"unfixed-C72-core0.receipt.json").read_text())
    assert json.loads((latest93/"results.json").read_text())==[prev93]
    assert (prev93["C"],prev93["shift"],prev93["sink"],prev93["core_id"],prev93["status"])==(72,4,14,0,"INFEASIBLE")
    assert not prev93["exact_upper_verified"] and not prev93["cap_full_replay"] and not prev93["formal_exclusion"]
    assert sha((latest93/"guarded-runner.py").read_bytes())==prev93["source_sha256"]=="9b164efd2ef2082e79f0d32183da2a9afbb91d2afc2bb578218ec4f0c6fb48bb"
    assert sha((latest93/"unfixed-C72-core0.pb").read_bytes())==prev93["model_sha256"]=="353bc9d7c7783bfac96f57f075d402f21faf23571da1bbf9afd04f4177fc9d41"
    assert sha((latest93/"unfixed-C72-core0.model.json").read_bytes())==prev93["model_description_sha256"]
    prior_screen=json.loads((latest93/"geometry-screen.json").read_text())
    assert sha((latest93/"geometry-screen.json").read_bytes())==prev93["geometry_screen_sha256"]
    assert prior_screen["chosen"]==[dict(C=72,shift=4,sink=14,core_id=0)]
    assert [(q["C"],q["core_id"],q["retained_arcs"]) for q in prior_screen["screened"]]==[(72,0,985),(108,3,3367),(116,5,3980)]
    prior_rows92=prior_rows;prior92=prior
    prior_rows=json.loads((latest93/"receipt-reconciliation.json").read_text())["rows"]
    prior={r["path"]:r for r in prior_rows}
    assert len(prior)==294
    assert [dict(r,prior_match=prior92[r["path"]]["prior_match"]) for r in prior_rows if r["path"] in prior92]==prior_rows92
    latest94=root/"cap-search/successor-20261214-neutral-degree-screen-94"
    for rel,h in json.loads((latest94/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    assert json.loads((latest94/"PACKED.json").read_text())=={}
    for rel,h in json.loads((latest94/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 94 frozen input changed",rel)
    last94=json.loads((latest94/"results.json").read_text())
    assert [(q["C"],q["core_id"],q["shift"],q["sink"],q["status"]) for q in last94]==[(108,3,14,24,"UNKNOWN"),(116,5,20,30,"UNKNOWN")]
    for q in last94:
        stem=latest94/f'screen-C{q["C"]}-core{q["core_id"]}'
        assert q==json.loads(stem.with_suffix(".relax.receipt.json").read_text())
        assert not q["exact_upper_verified"] and not q["cap_full_replay"] and not q["formal_exclusion"]
        for suffix,key in ((".relax.pb","model_sha256"),(".hall.json","hall_sha256"),(".json","pruning_trace_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==q[key]
        assert sha((latest94/"guarded-runner.py").read_bytes())==q["source_sha256"]=="7b1d51d0c96ece07c98c64047b5755b6f474f8e37a3a48c1fea10518e1fb3dbb"
    prior_rows94=json.loads((latest94/"receipt-reconciliation.json").read_text())["rows"]
    prior94={q["path"]:q for q in prior_rows94};assert len(prior94)==296
    assert [dict(q,prior_match=prior[q["path"]]["prior_match"]) for q in prior_rows94 if q["path"] in prior]==prior_rows
    assert (latest94/"REPORT.md").is_file()
    # Reconcile the successful generation 95 checkpoint and independently audit
    # every exact catalogue coefficient, residue, table cardinality and bound.
    import math
    latest95=root/"cap-search"/"successor-20261214-crt-pole-catalogue-95"
    for rel,h in json.loads((latest95/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    assert json.loads((latest95/"PACKED.json").read_text())=={}
    for rel,h in json.loads((latest95/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 95 frozen input changed",rel)
    last95=json.loads((latest95/"results.json").read_text())
    assert [(q["C"],q["core_id"],q["shift"],q["sink"],q["status"]) for q in last95]==[(108,3,14,24,"UNKNOWN"),(116,5,20,30,"UNKNOWN")]
    crt_review=[]
    for q in last95:
        stem=latest95/f'screen-C{q["C"]}-core{q["core_id"]}'
        assert q==json.loads(stem.with_suffix(".relax.receipt.json").read_text())
        assert not q["exact_upper_verified"] and not q["cap_full_replay"] and not q["formal_exclusion"]
        for suffix,key in ((".relax.pb","model_sha256"),(".hall.json","hall_sha256"),(".json","pruning_trace_sha256"),(".crt-catalogues.json","crt_catalogue_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==q[key]
        assert sha((latest95/"guarded-runner.py").read_bytes())==q["source_sha256"]=="e111033b3e81dcfccd361827e17c11fa10d6b80584b2131350b595e82e74804f"
        retained=json.loads(stem.with_suffix(".json").read_text())["retained_arcs"]
        cats=json.loads(stem.with_suffix(".crt-catalogues.json").read_text())
        assert sha(json.dumps(retained,separators=(",",":")).encode())==q["retained_sha256"]
        assert len(retained)==q["retained_arcs"]
        seen=set();tables=quotients=eligible=0
        for row in cats:
            ix=row["indices"]
            assert len(ix)==len(set(ix)) and not seen.intersection(ix)
            seen.update(ix)
            assert all(sum(retained[i])==row["pole"] for i in ix)
            d=[retained[i][1]-retained[i][0] for i in ix]
            L=math.lcm(*map(abs,d));w=[L//v for v in d];B=sum(map(abs,w))
            assert L==int(row["lcm"]) and w==list(map(int,row["weights"])) and B==int(row["bound"])
            prod=1
            for mod in row["moduli"]:
                m=mod["modulus"]
                assert m>1 and math.gcd(prod,m)==1
                prod*=m
                rr=[(i,(v+m//2)%m-m//2) for i,v in enumerate(w)]
                rr=[(i,r) for i,r in rr if r]
                assert [list(t) for t in rr]==mod["support"]
                if mod["mode"]=="complete_table":
                    counts=[1]+[0]*(m-1)
                    for i,r in rr:
                        nxt=counts.copy()
                        for j,c in enumerate(counts):nxt[(j+r)%m]+=c
                        counts=nxt
                    assert counts[0]==mod["rows"]
                    tables+=1
                elif mod["mode"]=="quotient":
                    lo=sum(min(0,r) for i,r in rr);hi=sum(max(0,r) for i,r in rr)
                    assert (-((-lo)//m),hi//m)==(mod["lower"],mod["upper"])
                    quotients+=1;eligible+=m<=9
                else:assert mod["mode"]=="zero" and not rr
            assert prod>B
        assert seen==set(range(len(retained))) and tables==q["residue_tables"] and quotients==q["quotient_rows"]
        crt_review.append(dict(C=q["C"],poles=len(cats),arcs=len(retained),tables=tables,quotients=quotients,automaton_eligible=eligible,catalogue_sha256=q["crt_catalogue_sha256"],pruning_sha256=q["pruning_trace_sha256"]))
    assert [(v["poles"],v["tables"],v["quotients"],v["automaton_eligible"]) for v in crt_review]==[(180,418,323,217),(201,465,380,257)]
    prior_rows95=json.loads((latest95/"receipt-reconciliation.json").read_text())["rows"]
    prior95={q["path"]:q for q in prior_rows95};assert len(prior95)==299
    assert [dict(q,prior_match=prior94[q["path"]]["prior_match"]) for q in prior_rows95 if q["path"] in prior94]==prior_rows94
    # Recover the exact generation 96 source and every new actual receipt.
    latest96=root/"cap-search"/"successor-20261214-crt-automaton-96"
    for rel,h in json.loads((latest96/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    assert json.loads((latest96/"PACKED.json").read_text())=={}
    for rel,h in json.loads((latest96/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 96 frozen input changed",rel)
    last96=json.loads((latest96/"results.json").read_text())
    assert [(q["C"],q["core_id"],q["shift"],q["sink"],q["status"]) for q in last96]==[(64,0,4,14,"INFEASIBLE"),(68,1,2,12,"INFEASIBLE"),(126,3,14,24,"UNKNOWN")]
    automaton_review=[]
    for q in last96:
        stem=latest96/f'screen-C{q["C"]}-core{q["core_id"]}'
        assert q==json.loads(stem.with_suffix(".relax.receipt.json").read_text())
        assert not q["exact_upper_verified"] and not q["cap_full_replay"] and not q["formal_exclusion"]
        for suffix,key in ((".relax.pb","model_sha256"),(".hall.json","hall_sha256"),(".json","pruning_trace_sha256"),(".crt-catalogues.json","crt_catalogue_sha256")):
            assert sha(stem.with_suffix(suffix).read_bytes())==q[key]
        assert sha((latest96/"guarded-runner.py").read_bytes())==q["source_sha256"]=="fca16047a85b63fd99049ac5bc4e9c5f299b0180e0855855878f502e2e4cd758"
        retained=json.loads(stem.with_suffix(".json").read_text())["retained_arcs"]
        cats=json.loads(stem.with_suffix(".crt-catalogues.json").read_text())
        assert sha(json.dumps(retained,separators=(",",":")).encode())==q["retained_sha256"]
        assert len(retained)==q["retained_arcs"]
        seen=set();tables=quotients=autos=states=transitions=0
        for row in cats:
            ix=row["indices"];assert len(ix)==len(set(ix)) and not seen.intersection(ix)
            seen.update(ix);assert all(sum(retained[i])==row["pole"] for i in ix)
            d=[retained[i][1]-retained[i][0] for i in ix]
            L=math.lcm(*map(abs,d));w=[L//v for v in d];B=sum(map(abs,w))
            assert (L,w,B)==(int(row["lcm"]),list(map(int,row["weights"])),int(row["bound"]))
            prod=1
            for mod in row["moduli"]:
                m=mod["modulus"];assert m>1 and math.gcd(prod,m)==1;prod*=m
                rr=[(i,(v+m//2)%m-m//2) for i,v in enumerate(w)]
                rr=[(i,r) for i,r in rr if r]
                assert [list(t) for t in rr]==mod["support"]
                if mod["mode"]=="complete_table":
                    counts=[1]+[0]*(m-1)
                    for i,r in rr:
                        nxt=counts.copy()
                        for j,c in enumerate(counts):nxt[(j+r)%m]+=c
                        counts=nxt
                    assert counts[0]==mod["rows"];tables+=1
                elif mod["mode"]=="quotient":
                    lo=sum(min(0,r) for i,r in rr);hi=sum(max(0,r) for i,r in rr)
                    assert (-((-lo)//m),hi//m)==(mod["lower"],mod["upper"]);quotients+=1
                elif mod["mode"]=="automaton":
                    vals=[r for i,r in rr];back=[{0}]
                    for r in reversed(vals):back.append(back[-1]|{(v-r)%m for v in back[-1]})
                    back=back[::-1];forward={0};counts=[1];nt=0
                    for k,r in enumerate(vals):
                        nxt=set()
                        for v in forward:
                            for b in (0,1):
                                u=(v+b*r)%m
                                if u in back[k+1]:nt+=1;nxt.add(u)
                        forward=nxt;counts.append(len(forward))
                    assert forward=={0} and counts==mod["state_counts"] and nt==mod["transitions"]
                    autos+=1;states+=sum(counts);transitions+=nt
                else:assert mod["mode"]=="zero" and not rr
            assert prod>B
        assert seen==set(range(len(retained)))
        assert (tables,quotients,autos,states,transitions)==tuple(q[k] for k in ("residue_tables","quotient_rows","residue_automata","automaton_states","automaton_transitions"))
        automaton_review.append(dict(C=q["C"],poles=len(cats),arcs=len(retained),tables=tables,quotients=quotients,automata=autos,states=states,transitions=transitions,catalogue_sha256=q["crt_catalogue_sha256"]))
    prior_rows96=json.loads((latest96/"receipt-reconciliation.json").read_text())["rows"]
    prior96={q["path"]:q for q in prior_rows96};assert len(prior96)==302
    assert [dict(q,prior_match=prior95[q["path"]]["prior_match"]) for q in prior_rows96 if q["path"] in prior95]==prior_rows95
    latest97=root/"cap-search"/"successor-20261214-gf2-affine-97"
    for rel,h in json.loads((latest97/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    assert json.loads((latest97/"PACKED.json").read_text())=={}
    for rel,h in json.loads((latest97/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Generation 97 frozen input changed",rel)
    prev97=json.loads((latest97/"screen-C126-core3.relax.receipt.json").read_text())
    assert json.loads((latest97/"results.json").read_text())==[prev97]
    assert (prev97["C"],prev97["core_id"],prev97["shift"],prev97["sink"],prev97["status"])==(126,3,14,24,"UNKNOWN")
    assert not prev97["exact_upper_verified"] and not prev97["cap_full_replay"] and not prev97["formal_exclusion"]
    assert sha((latest97/"guarded-runner.py").read_bytes())==prev97["source_sha256"]=="e18950f2ae0dc57f7f2da476e33bfc08fca11f2b6f50f3f2bef0cd8222e4d40b"
    for suffix,k in ((".json","pruning_trace_sha256"),(".crt-catalogues.json","crt_catalogue_sha256"),(".gf2-projection.json","gf2_projection_sha256"),(".hall.json","hall_sha256"),(".relax.pb","model_sha256")):
        assert sha((latest97/("screen-C126-core3"+suffix)).read_bytes())==prev97[k]
    prior_rows97=json.loads((latest97/"receipt-reconciliation.json").read_text())["rows"]
    prior97={q["path"]:q for q in prior_rows97};assert len(prior97)==306
    assert [dict(q,prior_match=prior96[q["path"]]["prior_match"]) for q in prior_rows97 if q["path"] in prior96]==prior_rows96
    recovered_checkpoint=OLD_CHECKPOINT
    receipt_rows=[]; review=[]; unresolved=[]
    for p in sorted(root.rglob("*")):
        if not p.is_file():continue
        rel=str(p.relative_to(research))
        if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
            raw=p.read_bytes();v=json.loads(raw);rs=list(objects(v))
            h=sha(raw);b=blob(raw)
            if rel in prior97:assert (h,b)==(prior97[rel]["sha256"],prior97[rel]["blob"])
            states=collections.Counter(str(q["status"]) for q in rs if "status" in q)
            solvers=sorted({str(q["solver"]) for q in rs if "solver" in q})
            receipt_rows.append(dict(path=rel,blob=b,bytes=len(raw),sha256=h,prior_match=rel in prior97,statuses=dict(states),solvers=solvers))
            assert all(not q.get("exact_upper_verified",False) and not q.get("cap_full_replay",False) for q in rs)
            assert all(str(q.get(k)) not in {str(C) for C in fresh_widths} for q in rs for k in ("C","width"))
            if not any(isinstance(q.get("C"),int) for q in rs):
                unresolved.append(p.parent.name)
                if p.parent.name in ("successor-20261205t2334z","successor-20261206t0403z"):
                    assert {q["packet_sha256"] for q in rs if "packet_sha256" in q}=={"d2dc360938525c6f90deb09d680c16a22331318378a3f1262d2fc4ba40186784"}
                else:
                    assert all(c["command"][2] in ("90","98","106") for c in v)
        if rel.removeprefix(DIR).startswith(("allowed-upper/","cap-review/","triage-upper/","cap-search/","cap-prefix-review/")) and rel.endswith((".md",".py",".cpp",".lean",".json",".jsonl",".txt")):
            raw=p.read_bytes(); review.append((rel,sha(raw)))
    receipt_rows.sort(key=lambda r:r["path"]);review.sort()
    assert len(receipt_rows)==308 and sum(r["prior_match"] for r in receipt_rows)==306
    assert [dict(q,prior_match=prior97[q["path"]]["prior_match"]) for q in receipt_rows if q["path"] in prior97]==prior_rows97
    assert [dict(q,prior_match=prior96[q["path"]]["prior_match"]) for q in receipt_rows if q["path"] in prior96]==prior_rows96
    assert [dict(q,prior_match=prior95[q["path"]]["prior_match"]) for q in receipt_rows if q["path"] in prior95]==prior_rows95
    assert [dict(q,prior_match=prior94[q["path"]]["prior_match"]) for q in receipt_rows if q["path"] in prior94]==prior_rows94
    old_receipts=[dict(r,prior_match=prior[r["path"]]["prior_match"]) for r in receipt_rows if r["path"] in prior]
    assert old_receipts==prior_rows
    old_receipts90=[dict(r,prior_match=prior90[r["path"]]["prior_match"]) for r in receipt_rows if r["path"] in prior90]
    assert old_receipts90==prior_rows90
    old_receipts89=[dict(r,prior_match=prior89[r["path"]]["prior_match"]) for r in receipt_rows if r["path"] in prior89]
    assert old_receipts89==prior_rows89
    old_receipts88=[dict(r,prior_match=prior88[r["path"]]["prior_match"]) for r in receipt_rows if r["path"] in prior88]
    assert old_receipts88==prior_rows88
    old_receipts87=[dict(r,prior_match=prior87[r["path"]]["prior_match"]) for r in receipt_rows if r["path"] in prior87]
    assert old_receipts87==prior_rows87
    old_receipts86=[dict(r,prior_match=prior86[r["path"]]["prior_match"]) for r in receipt_rows if r["path"] in prior86]
    assert old_receipts86==prior_rows86
    old_receipts85=[dict(r,prior_match=prior85[r["path"]]["prior_match"]) for r in receipt_rows if r["path"] in prior85]
    assert old_receipts85==prior_rows85
    assert sha(json.dumps(old_receipts85,sort_keys=True).encode())=="a7bf5294c38aea616a9976f572bbf0fe334f1e36db53ebc36228a29bff703b41"
    review97=[r for r in review if not r[0].startswith(DIR+"cap-search/successor-20261214-gf2-affine-97/")]
    assert len(review97)==3343 and len(review)>len(review97)
    review96=[r for r in review97 if not r[0].startswith(DIR+"cap-search/successor-20261214-crt-automaton-96/")]
    assert len(review96)==3297 and len(review)>len(review96)
    review95=[r for r in review96 if not r[0].startswith(DIR+"cap-search/successor-20261214-crt-pole-catalogue-95/")]
    assert len(review95)==3256 and len(review)>len(review95)
    review94=[r for r in review95 if not r[0].startswith(DIR+"cap-search/successor-20261214-neutral-degree-screen-94/")]
    assert len(review94)==3218 and len(review)>len(review94)
    review93=[r for r in review94 if not r[0].startswith(DIR+"cap-search/successor-20261214-support-screen-93/")]
    assert len(review93)==3165 and len(review)>len(review93)
    review92=[r for r in review93 if not r[0].startswith(DIR+"cap-search/successor-20261214-c104-core0-92/")]
    assert len(review92)==3115 and len(review)>len(review92)
    review91=[r for r in review92 if not r[0].startswith(DIR+"cap-search/successor-20261214-c102-core1-91/")]
    assert len(review91)==3065
    review90=[r for r in review91 if not r[0].startswith(DIR+"cap-search/successor-20261214-c100-core2-90/")]
    assert len(review90)==3015
    review89=[r for r in review90 if not r[0].startswith(DIR+"cap-search/successor-20261214-c94-core4-89/")]
    assert len(review89)==2965
    review88=[r for r in review89 if not r[0].startswith(DIR+"cap-search/successor-20261214-c74-core4-88/")]
    assert len(review88)==2916
    review87=[r for r in review88 if not r[0].startswith(DIR+"cap-search/successor-20261214-c82-87/")]
    assert len(review87)==2867
    review86=[r for r in review87 if not r[0].startswith(DIR+"cap-search/successor-20261214-c86-86/")]
    assert len(review86)==2817
    old_review=[r for r in review86 if not r[0].startswith(DIR+"cap-search/successor-20261214-c92-85/")]
    assert len(old_review)==2767 and sha(json.dumps(old_review,sort_keys=True).encode())=="5582a3fd617db6524359517862beda764bf6d8e2cb614c0304cec97c9f0e223a"
    assert len(review)>len(old_review)
    assert {r["path"] for r in receipt_rows if not r["prior_match"]}=={DIR+"cap-search/successor-20261214-gf2-affine-97/"+q for q in ("results.json","screen-C126-core3.relax.receipt.json")}
    assert len(unresolved)==7
    latest_receipt=json.loads((latest/"unfixed-C96-core5-filtered-rank.receipt.json").read_text())
    latest_result=json.loads((latest/"results.json").read_text())
    assert latest_result==[latest_receipt] or latest_result==latest_receipt
    assert latest_receipt["status"]=="BUDGET"
    for rel,h in json.loads((latest/"MANIFEST.json").read_text()).items():assert sha((research/rel).read_bytes())==h
    print("ACTUAL_RECEIPTS_RECONCILED="+str(actual_receipts),flush=True)
    binary=tmp/"row_dlx"
    subprocess.run([sys.executable,"-c","import numpy, scipy; print(numpy.__version__,scipy.__version__)"],check=True,env=env)
    subprocess.run([sys.executable,"-m","pip","install","ortools==9.15.6755"],check=True,env=env,timeout=150)
    generation=None;checkpoint=recovered_checkpoint
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261214-affine-quotient-98"
        out.mkdir(exist_ok=False)
        claim_time=monotonic()
        def renew_if_due():
            global claim_time
            if monotonic()-claim_time>=300:
                receipt=transition("heartbeat")
                with (out/"heartbeats.jsonl").open("a") as f: f.write(json.dumps(receipt)+"\n")
                claim_time=monotonic()
        (out/"history.txt").write_text(history)
        (out/"receipt-reconciliation.json").write_text(json.dumps(dict(rows=receipt_rows,review_files=len(review),audit_run=49197056267,geometry_widths=sorted(fresh_widths)),indent=2,sort_keys=True)+"\n")
        (out/"prior-crt-review.json").write_text(json.dumps(crt_review,indent=2)+"\n")
        (out/"prior-automaton-review.json").write_text(json.dumps(automaton_review,indent=2)+"\n")
        (out/"claim.json").write_text(json.dumps(claim,indent=2)+"\n")
        (out/"frozen-inputs.json").write_text(json.dumps(deps,indent=2)+"\n")
        # New method: one Boolean per physical arc, exact signed-digit carry
        # equations for each rational pole, and one circuit with five virtual
        # closing arcs. No row-catalogue truncation or floating coefficient.
        # The fixed rows are neutral, so their deletion leaves zero pole sums.
        import collections, fractions, itertools, math, random
        sys.path.insert(0,str(root/"cap-search/row-dlx"))
        import run as native
        cp,engine_hashes=native.phys.load_engine()
        (out/"engine.json").write_text(json.dumps(engine_hashes,indent=2)+"\n")
        shutil.copyfile(__file__,out/"guarded-runner.py")
        def soften_poles(exact,groups):
            # Copy the exact model; only the specified linear equations may be disabled.
            relaxed=exact.clone()
            old_constraints=len(exact.proto.constraints)
            seen=set(); flags={}
            for S,indices in sorted(groups.items()):
                assert indices and not seen.intersection(indices)
                seen.update(indices)
                flag=relaxed.new_bool_var(f"relax_pole_{S}")
                flags[S]=flag
                for idx in indices:
                    assert 0<=idx<old_constraints
                    con=relaxed.proto.constraints[idx]
                    assert not list(con.enforcement_literal)
                    con.enforcement_literal.append(flag.Not().index)
                    assert list(relaxed.proto.constraints[idx].enforcement_literal)==[flag.Not().index]
                    assert not list(exact.proto.constraints[idx].enforcement_literal)
            assert len(relaxed.proto.constraints)==old_constraints
            relaxed.minimize(sum(flags.values()))
            assert not relaxed.validate(),relaxed.validate()
            return relaxed,flags
        def test_softening():
            # Exhaustive assignments of three arcs; one hard pole and two soft poles,
            # one of which has a redundant congruence. Test exact objective and
            # independently verify that hard constraints cannot be bypassed.
            total=0
            for vals in itertools.product((0,1),repeat=3):
                m=cp.CpModel(); x=[m.new_bool_var(f"x{i}") for i in range(3)]
                for v,a in zip(x,vals):m.add(v==a)
                m.add(x[0]+x[1]<=1)
                groups={10:[len(m.proto.constraints)]}
                m.add(x[0]-x[2]==0)
                groups[10].append(len(m.proto.constraints))
                m.add(x[0]+x[2]!=1)
                groups[12]=[len(m.proto.constraints)]
                m.add(x[1]-x[2]==0)
                r,flags=soften_poles(m,groups)
                sol=cp.CpSolver();sol.parameters.num_search_workers=1
                status=sol.solve(r)
                if vals[0]+vals[1]>1:
                    assert status==cp.INFEASIBLE
                else:
                    want=int(vals[0]!=vals[2])+int(vals[1]!=vals[2])
                    assert status==cp.OPTIMAL and int(sol.objective_value)==want
                    assert sol.value(flags[10])==int(vals[0]!=vals[2])
                    assert sol.value(flags[12])==int(vals[1]!=vals[2])
                    total+=1
                ex=cp.CpSolver();ex.parameters.num_search_workers=1
                es=ex.solve(m)
                assert (es in (cp.OPTIMAL,cp.FEASIBLE))==(vals[0]+vals[1]<=1 and vals[0]==vals[1]==vals[2])
            return dict(assignments=8,hard_feasible=total,exact_clone_unchanged=True,grouped_objective=True)
        relaxation_controls=test_softening()
        (out/"pole-relax-controls.json").write_text(json.dumps(relaxation_controls,indent=2)+"\n")
        def local_slots(arcs,selected,bad,extra):
            # A perfect matching identifies every head with its incumbent tail.
            # Locking an incumbent edge locks both of its degree slots.
            arcs=set(map(tuple,arcs)); selected=list(map(tuple,selected))
            tails={a for a,b in selected}; inv={b:a for a,b in selected}
            assert len(tails)==len(inv)==len(selected) and set(selected)<=arcs
            assert {a for a,b in arcs}==tails and {b for a,b in arcs}==set(inv)
            seed={a for a,b in selected if a+b in bad}
            assert seed and 0<=extra<len(tails)
            touch=collections.Counter(); incident=collections.Counter()
            good=collections.Counter()
            for a,b in arcs:
                t=inv[b]
                if a+b in bad:
                    if a not in seed:
                        incident[a]+=1
                        touch[a]+=int(t in seed)
                    if t not in seed:
                        incident[t]+=1
                        touch[t]+=int(a in seed)
                elif a in seed and t not in seed:
                    good[t]+=1
                elif t in seed and a not in seed:
                    good[a]+=1
            rank=sorted(tails-seed,key=lambda a:(-touch[a],-incident[a],-good[a],a))
            unlocked=seed|set(rank[:extra])
            locked=sorted((a,b) for a,b in selected if a not in unlocked)
            assert len(locked)+len(unlocked)==len(selected)
            return seed,unlocked,locked,rank
        def lock_incumbent(model,vs,arcs,locked):
            index={tuple(e):i for i,e in enumerate(arcs)}
            assert len(index)==len(vs) and set(locked)<=set(index)
            prior=len(model.proto.constraints)
            for e in locked:model.add(vs[index[e]]==1)
            assert len(model.proto.constraints)==prior+len(locked)
        def test_local_slots():
            # Independent exhaustive permutation comparison of locked-slot models.
            tails=list(range(1,5));heads=list(range(10,14))
            arcs=list(itertools.product(tails,heads));inc=list(zip(tails,heads))
            class Collect(cp.CpSolverSolutionCallback):
                def __init__(self,vs):
                    super().__init__();self.vs=vs;self.rows=set()
                def on_solution_callback(self):
                    self.rows.add(tuple(e for e,v in zip(arcs,self.vs) if self.value(v)))
            checks=0;covers=0
            for bad in ({11},{13,15},{17}):
                for extra in (0,1,2):
                    seed,unlocked,locked,rank=local_slots(arcs,inc,bad,extra)
                    m=cp.CpModel();vs=[m.new_bool_var(f"x{i}") for i in range(len(arcs))]
                    for a in tails:m.add(sum(v for (x,y),v in zip(arcs,vs) if x==a)==1)
                    for b in heads:m.add(sum(v for (x,y),v in zip(arcs,vs) if y==b)==1)
                    # A hard non-degree restriction must survive the local model.
                    m.add(vs[0]+vs[5]<=1)
                    lock_incumbent(m,vs,arcs,locked)
                    expected=set()
                    for q in itertools.permutations(heads):
                        row=tuple(zip(tails,q))
                        if (1,10) in row and (2,11) in row:continue
                        if all((a,b) in row for a,b in locked):expected.add(row)
                    sol=cp.CpSolver();sol.parameters.enumerate_all_solutions=True
                    sol.parameters.num_search_workers=1
                    cb=Collect(vs);status=sol.solve(m,cb)
                    assert status in (cp.OPTIMAL,cp.INFEASIBLE) and cb.rows==expected
                    assert all(a in unlocked for a,b in inc if a+b in bad)
                    checks+=1;covers+=len(expected)
            return dict(neighborhoods=checks,enumerated_feasible_covers=covers)
        local_controls=test_local_slots()
        (out/"local-repair-controls.json").write_text(json.dumps(local_controls,indent=2)+"\n")
        def release_choice(arcs,incumbent,locked,choices):
            # Score a lock by the additional supported arcs between currently
            # unlocked tail/head pairs when this lock is removed. The score is
            # a deterministic heuristic, never a mathematical exclusion.
            inv={b:a for a,b in incumbent}
            free={a for a,b in incumbent}-{a for a,b in locked}
            scores=collections.Counter()
            for a,b in arcs:
                t=inv[b]
                if a!=t:
                    if a in free: scores[t]+=1
                    if t in free: scores[a]+=1
            assert choices and set(choices)<=set(locked)
            return min(choices,key=lambda e:(-scores[e[0]],e))
        def test_assumptions():
            # The exact constraints force a conflict only under the locks.
            # Exhaustively verify the diagnostic core on a tiny fixture.
            m=cp.CpModel()
            x=[m.new_bool_var(f"assumption_test_{i}") for i in range(3)]
            m.add(x[0]+x[1]<=1);m.add(x[1]+x[2]<=1)
            m.add_assumptions(x)
            sol=cp.CpSolver();sol.parameters.num_search_workers=1
            assert sol.solve(m)==cp.INFEASIBLE
            core=list(sol.sufficient_assumptions_for_infeasibility())
            assert core and set(core)<={v.index for v in x}
            assert not any(all(a[i] for i in core) and a[0]+a[1]<=1 and a[1]+a[2]<=1 for a in itertools.product((0,1),repeat=3))
            m.clear_assumptions()
            m.add_assumptions([x[0],x[2]])
            assert sol.solve(m) in (cp.OPTIMAL,cp.FEASIBLE)
            assert sol.value(x[0])==sol.value(x[2])==1 and sol.value(x[1])==0
            aa=list(itertools.product(range(3),range(10,13)))
            inc=list(zip(range(3),range(10,13)))
            locks=inc[1:]
            assert release_choice(aa,inc,locks,locks) in locks
            return dict(core=core,exhaustive_fixture_assignments=8,assumption_reset=True,heuristic_fixture=True)
        core_controls=test_assumptions()
        (out/"assumption-controls.json").write_text(json.dumps(core_controls,indent=2)+"\n")
        def add_rank_forest(m, variables, endpoints, count):
            # For selected directed edges enforce a strict topological order.
            # With at most one incoming/outgoing edge this is precisely a union
            # of paths on the contracted neutral fixed components.
            ranks=[m.new_int_var(0,count-1,f"forest_rank_{i}") for i in range(count)]
            for v,(a,b) in zip(variables,endpoints):
                m.add(ranks[a]+1<=ranks[b]).only_enforce_if(v)
        def test_rank_forest():
            # All subsets of the six directed arcs on three vertices: compare
            # fixed Boolean model feasibility with independent union-find and degrees.
            es=[(a,b) for a in range(3) for b in range(3) if a!=b]
            feasible=0
            for bits in itertools.product((0,1),repeat=len(es)):
                m=cp.CpModel(); vv=[m.new_bool_var(f"test{i}") for i in range(len(es))]
                for v,x in zip(vv,bits):m.add(v==x)
                for j in range(3):
                    m.add(sum(v for v,(a,b) in zip(vv,es) if a==j)<=1)
                    m.add(sum(v for v,(a,b) in zip(vv,es) if b==j)<=1)
                add_rank_forest(m,vv,es,3)
                chosen=[e for e,x in zip(es,bits) if x]
                parent=list(range(3))
                def root(u):
                    while parent[u]!=u:u=parent[u]
                    return u
                want=len({a for a,b in chosen})==len(chosen)==len({b for a,b in chosen})
                for a,b in chosen:
                    u,v=root(a),root(b)
                    if u==v:want=False
                    else:parent[u]=v
                sol=cp.CpSolver();sol.parameters.num_search_workers=1
                status=sol.solve(m)
                assert status in (cp.OPTIMAL,cp.FEASIBLE,cp.INFEASIBLE)
                assert (status in (cp.OPTIMAL,cp.FEASIBLE))==want
                feasible+=want
            return dict(exhaustive_subsets=64,feasible_forests=feasible)
        forest_controls=test_rank_forest()
        (out/"forest-controls.json").write_text(json.dumps(forest_controls,indent=2)+"\n")
        def replay(rows):
            parent=list(range(nc))
            def find(u):
                while parent[u]!=u:u=parent[u]
                return u
            flat=[]
            for S,row in rows:
                assert row and all(a+b==S and a!=b and a in outs and b in ins for a,b in row)
                assert sum(fractions.Fraction(1,b-a) for a,b in row)==0
                for a,b in row:
                    u,v=find(comp[a]),find(comp[b])
                    assert u!=v
                    parent[u]=v
                    flat.append((a,b))
            assert len({a for a,b in flat})==len(flat)==len({b for a,b in flat})
            return flat,{k:find(v) for k,v in comp.items()},[find(i) for i in range(nc)]
        base_digit=16
        def digits(w,k):
            return [(-1 if w<0 else 1)*((abs(w)//(base_digit**j))%base_digit) for j in range(k)]
        def n_digits(weights):
            top=max(map(abs,weights),default=0)
            k=1
            while top>=base_digit**k:k+=1
            return k
        # For weights w_i and Boolean x_i, digit equations
        # sum(d_ij*x_i)+carry_j=16*carry_(j+1), carry_0=carry_k=0.
        # Multiplying by 16^j and summing telescopes to sum(w_i*x_i)=0.
        # Conversely divisibility of successive low digits determines
        # integer carries; |carry|<=number of selected arcs by induction.
        # Independent controls: exact integer sums, signed digit reconstruction,
        # and all 64 Boolean assignments in 250 deterministic domains.
        rng=random.Random(316208)
        controls=0;neutral=0
        for _ in range(250):
            w=[rng.randint(-10**15,10**15) for j in range(5)]
            w.append(-sum(w[:3]) if _%2 else rng.randint(-10**15,10**15))
            k=n_digits(w);ds=[digits(q,k) for q in w]
            assert all(sum(d*base_digit**j for j,d in enumerate(dd))==q for q,dd in zip(w,ds))
            for x in itertools.product((0,1),repeat=6):
                want=sum(q*v for q,v in zip(w,x))==0
                carry=0;ok=True
                for j in range(k):
                    q=carry+sum(dd[j]*v for dd,v in zip(ds,x))
                    if q%base_digit:
                        ok=False;break
                    carry=q//base_digit
                    assert abs(carry)<=6
                got=ok and carry==0
                assert got==want
                controls+=1;neutral+=want
        (out/"controls.json").write_text(json.dumps(dict(assignments=controls,neutral=neutral,base=base_digit,seed=316208),indent=2)+"\n")
        # Unlike the eight fixed-row residual domains, use every admissible
        # physical high-high arc, no Hall-row catalogue and no imposed rows.
        # Exact unique maximal p-adic span pruning is safe: multiply a pole
        # equation by its LCM and reduce modulo p; at most one orientation
        # of a span can occur in an acyclic path, so its unit cannot cancel.
        def prune(arcs):
            groups=collections.defaultdict(list)
            for a,b in arcs: groups[a+b].append((a,b))
            maxspan=max((abs(b-a) for a,b in arcs),default=1)
            primes=[p for p in range(2,maxspan+1) if all(p%d for d in range(2,math.isqrt(p)+1))]
            kept=[]; removed=[]
            for S,es in sorted(groups.items()):
                spans=set(abs(b-a) for a,b in es)
                while spans:
                    gone=False
                    for p in primes:
                        vals={}
                        for d in spans:
                            q=d;v=0
                            while q%p==0:q//=p;v+=1
                            vals[d]=v
                        vmax=max(vals.values())
                        top=[d for d,v in vals.items() if v==vmax]
                        if vmax>0 and len(top)==1:
                            d=top[0];L=math.lcm(*spans)
                            assert (L//d)%p and all((L//e)%p==0 for e in spans if e!=d)
                            removed.append(dict(S=S,span=d,prime=p,remaining=sorted(spans)))
                            spans.remove(d);gone=True;break
                    if not gone:break
                kept.extend((a,b) for a,b in es if abs(b-a) in spans)
            return sorted(kept),removed
        # Every pole has disjoint unordered pairs indexed by positive span.
        # Each pair permits no edge or one available orientation; choosing both
        # would be a directed 2-cycle. For modulus m|LCM, compute exact
        # reachable residues for prefixes and suffixes of these choices.
        # If a directed arc has no completion even in this relaxed projection,
        # it cannot belong to any exact zero row. Recompute LCM after deletions.
        # This is not a finite neutral-row catalogue or a fixed-row search.
        def rotate(bits,r,m):
            r%=m
            return ((bits<<r)|(bits>>(m-r)))&((1<<m)-1)
        def reachable(bits,rs,m):
            q=0
            for r in rs:q|=rotate(bits,r,m)
            return q
        def modular_supported(groups,m):
            # groups: lists of (unique arc ID, signed exact weight).
            choices=[{0}|{w%m for _,w in group} for group in groups]
            pref=[1]
            for rs in choices:pref.append(reachable(pref[-1],rs,m))
            suff=[0]*(len(groups)+1);suff[-1]=1
            for j in range(len(groups)-1,-1,-1):
                suff[j]=reachable(suff[j+1],choices[j],m)
            keep=set()
            for j,group in enumerate(groups):
                neg=sum(1<<((-i)%m) for i in range(m) if (suff[j+1]>>i)&1)
                for e,w in group:
                    if pref[j]&rotate(neg,-w,m):keep.add(e)
            return keep
        # Independent explicit product enumeration checks orientation-level
        # support, including one-sided pairs and negative integer weights.
        checks=0
        for t in range(300):
            m=rng.randint(2,51);gs=[];idx=0
            for j in range(rng.randint(1,7)):
                w=rng.randint(1,200)
                g=[]
                for sign in ((1,-1) if rng.randrange(3)==0 else (rng.choice((-1,1)),)):
                    g.append((idx,sign*w));idx+=1
                gs.append(g)
            brute=set()
            for choice in itertools.product(*[[(None,0)]+g for g in gs]):
                if sum(w for _,w in choice)%m==0:
                    brute.update(e for e,w in choice if e is not None)
                checks+=1
            assert modular_supported(gs,m)==brute
        def prime_powers(spans):
            powers={}
            for d in spans:
                n=d;p=2
                while p*p<=n:
                    v=1
                    while n%p==0:n//=p;v*=p
                    if v>1:powers[p]=max(v,powers.get(p,1))
                    p+=1
                if n>1:powers[n]=max(n,powers.get(n,1))
            return sorted(powers.values())
        def moduli(spans):
            pp=prime_powers(spans)
            return sorted(set(pp)|{a*b for a,b in itertools.combinations(pp,2) if a*b<=256})
        def modular_prune(arcs):
            groups=collections.defaultdict(list)
            for a,b in arcs:groups[a+b].append((a,b))
            kept=[];removed=[]
            for j,(S,es) in enumerate(sorted(groups.items())):
                if j%10==0:renew_if_due()
                while es:
                    by=collections.defaultdict(list)
                    L=math.lcm(*(abs(b-a) for a,b in es))
                    for a,b in es:by[abs(b-a)].append(((a,b),L//(b-a)))
                    changed=False
                    for m in moduli(by):
                        assert L%m==0
                        support=modular_supported(list(by.values()),m)
                        bad=sorted(set(es)-support)
                        if bad:
                            removed.append(dict(S=S,modulus=m,lcm=str(L),removed=bad,domain_size=len(es)))
                            es=[e for e in es if e in support]
                            changed=True;break
                    if not changed:break
                kept.extend(es)
            return sorted(kept),removed
        # Twelve reviewed universal closures (six even and six odd).
        # For all 120 physical wirings W, some V makes V o W a 5-cycle.
        # This does not restrict the physical map, unlike requiring one V.
        V_even=[(0,1,2,3,4),(0,1,3,4,2),(0,2,1,4,3),
                (1,0,3,2,4),(1,2,4,0,3),(2,4,0,3,1)]
        V_family=V_even+[(v[1],v[0],*v[2:]) for v in V_even]
        def single_cycle(W,V):
            q=0;seen=set()
            while q not in seen:seen.add(q);q=V[W[q]]
            return q==0 and len(seen)==5
        cov=[sum(single_cycle(W,V) for V in V_family) for W in itertools.permutations(range(5))]
        assert min(cov)>0
        (out/"projection-controls.json").write_text(json.dumps(dict(exact_product_assignments=checks,closure_family=V_family,coverage_histogram=dict(collections.Counter(cov))),indent=2)+"\n")
        # Exact neutral rows are computed by meet-in-the-middle on span
        # groups. A group chooses none or one orientation, never both.
        # The complete zero-sum join is used only if both products and the
        # complete output fit bounded sizes. Otherwise retain the original
        # exact equations with NO row restriction or arc deletion.
        # Channel row choice to the same literal physical arc variables,
        # allowing degree and circuit constraints to propagate across poles.
        def complete_rows(groups,product_limit=100000,row_limit=3000):
            opts=[[(None,0)]+g for g in groups]
            # Balance products to avoid a skewed split with one-sided spans.
            sides=[[],[]]; sizes=[1,1]
            for g in sorted(opts,key=len,reverse=True):
                j=0 if sizes[0]<=sizes[1] else 1
                sides[j].append(g);sizes[j]*=len(g)
            if max(sizes)>product_limit:return None
            def choices(side):
                for row in itertools.product(*side):
                    yield sum(w for i,w in row),tuple(i for i,w in row if i is not None)
            by=collections.defaultdict(list)
            for w,row in choices(sides[0]):by[w].append(row)
            result=[]
            for w,row in choices(sides[1]):
                match=by.get(-w,())
                if len(result)+len(match)>row_limit:return None
                result.extend(tuple(sorted(a+row)) for a in match)
            assert len(result)==len(set(result)) and () in result
            return sorted(result)
        def forest_ok(edges):
            parent={}
            tails=set();heads=set()
            def find(a):
                while parent.get(a,a)!=a:a=parent[a]
                return a
            for a,b in edges:
                if a in tails or b in heads:return False
                tails.add(a);heads.add(b)
                u,v=find(a),find(b)
                if u==v:return False
                parent[u]=v
            return True
        # Independent directed successor traversal of all partial injections on 4 vertices.
        geometry_checks=0
        for count in range(5):
            for tails in itertools.combinations(range(4),count):
                for heads in itertools.permutations(range(4),count):
                    edges=list(zip(tails,heads)); nxt=dict(edges); ok=True
                    for start in range(4):
                        seen=set();u=start
                        while u in nxt:
                            if u in seen:
                                ok=False;break
                            seen.add(u);u=nxt[u]
                    assert forest_ok(edges)==ok
                    geometry_checks+=1
        (out/"degree-cover-controls.json").write_text(json.dumps(dict(partial_injections=geometry_checks),indent=2)+"\n")
        table_checks=0
        for t in range(160):
            gs=[];idx=0
            for j in range(rng.randint(1,7)):
                w=rng.randint(1,30);g=[]
                for sign in ((1,-1) if rng.randrange(2)==0 else (rng.choice((-1,1)),)):
                    g.append((idx,sign*w));idx+=1
                gs.append(g)
            expect=set()
            for choice in itertools.product(*[[(None,0)]+g for g in gs]):
                if sum(w for _,w in choice)==0:
                    expect.add(tuple(sorted(i for i,w in choice if i is not None)))
                table_checks+=1
            assert set(complete_rows(gs))==expect
            assert complete_rows(gs,product_limit=0) is None
            assert complete_rows(gs,row_limit=0) is None
        (out/"row-channel-controls.json").write_text(json.dumps(dict(brute_assignments=table_checks,seed=316208,product_limit=100000,row_limit=3000),indent=2)+"\n")
        # A complete row at pole S fixes its own tail/head slots and excludes
        # every other S arc. Any full cap extending it induces a perfect
        # matching of the residual slots in the remaining arc graph.
        # A missing perfect matching is a sound necessary-condition rejection.
        # Repeat with the union of supported arcs at enumerated poles; an
        # oversized catalogue is never restricted by this operation.
        import numpy as np
        from scipy.sparse import csr_matrix
        from scipy.sparse.csgraph import maximum_bipartite_matching
        def has_matching(graph,ts,hs):
            assert len(ts)==len(hs)
            if not ts:return True
            residual=graph[np.ix_(ts,hs)]
            return bool(np.all(maximum_bipartite_matching(csr_matrix(residual),perm_type="column")>=0))
        hall_controls=0
        hrng=random.Random(316208)
        for n in range(1,7):
            for _ in range(90):
                graph=np.array([[hrng.randrange(3) for j in range(n)] for i in range(n)])
                perm=list(range(n));hrng.shuffle(perm)
                row=[(i,j) for i,j in enumerate(perm) if graph[i,j]==1 and hrng.randrange(2)]
                ts=[i for i in range(n) if i not in {a for a,b in row}]
                hs=[j for j in range(n) if j not in {b for a,b in row}]
                want=any(all(graph[a,b]==2 for a,b in zip(ts,p)) for p in itertools.permutations(hs))
                assert has_matching(graph==2,ts,hs)==want
                hall_controls+=1
        (out/"conditional-hall-controls.json").write_text(json.dumps(dict(exhaustive_residual_matching_cases=hall_controls,seed=316208),indent=2)+"\n")
        def hall_catalogues(arcs,poles,rt,rh,contracted):
            ti={a:j for j,a in enumerate(rt)};hi={b:j for j,b in enumerate(rh)}
            xy=[(ti[a],hi[b]) for a,b in arcs]
            cats={}; cycle_rejected=0
            for S,ix in sorted(poles.items()):
                L=math.lcm(*(abs(arcs[i][1]-arcs[i][0]) for i in ix))
                groups=collections.defaultdict(list)
                for i in ix:
                    a,b=arcs[i];groups[abs(b-a)].append((i,L//(b-a)))
                rows=complete_rows(list(groups.values()))
                if rows is not None:
                    assert () in rows
                    keep=[row for row in rows if forest_ok([(contracted[arcs[i][0]],contracted[arcs[i][1]]) for i in row])]
                    cycle_rejected+=len(rows)-len(keep);rows=keep
                cats[S]=rows
                renew_if_due()
            initial_counts={str(S):len(rows) if rows is not None else None for S,rows in cats.items()}
            fallback={i for S,ix in poles.items() if cats[S] is None for i in ix}
            active=set(range(len(arcs)));audit=[]
            for iteration in range(2):
                graph=np.zeros((len(rt),len(rh)),dtype=bool)
                for i in active:graph[xy[i]]=True
                next_active=set(fallback); rejected=[];tested=0
                for S,ix in sorted(poles.items()):
                    rows=cats[S]
                    if rows is None:continue
                    external=graph.copy()
                    for i in ix:external[xy[i]]=False
                    keep=[]
                    for row in rows:
                        assert set(row)<=active
                        used_t={xy[i][0] for i in row};used_h={xy[i][1] for i in row}
                        assert len(used_t)==len(row)==len(used_h)
                        ts=[j for j in range(len(rt)) if j not in used_t]
                        hs=[j for j in range(len(rh)) if j not in used_h]
                        tested+=1
                        if has_matching(external,ts,hs):
                            keep.append(row);next_active.update(row)
                        else:rejected.append([S,list(row)])
                        if tested%100==0:renew_if_due()
                    cats[S]=keep
                assert fallback<=next_active<=active
                audit.append(dict(iteration=iteration+1,input_active_arcs=len(active),output_active_arcs=len(next_active),tested_rows=tested,rejected_rows=rejected,removed_arc_indices=sorted(active-next_active)))
                if next_active==active:break
                active=next_active
            return cats,cycle_rejected,dict(initial_counts=initial_counts,fallback_arcs=len(fallback),rounds=audit)
        # A selected complete row R occupies degree slots. At every other
        # complete pole, an arc e can be selected only if some row containing
        # e avoids ALL occupied slots of R. This is stronger than deleting
        # the incident arcs individually. Fallback poles are never restricted
        # by the catalogue calculation. Python integers are exact bitsets.
        def pair_conflicts(cats,arcs):
            slot_masks=collections.defaultdict(dict)
            support={}
            for S,rows in sorted(cats.items()):
                if rows is None:continue
                masks=collections.defaultdict(int)
                for j,row in enumerate(rows):
                    for i in row:masks[i]|=1<<j
                support[S]=masks
                for i,bits in masks.items():
                    a,b=arcs[i]
                    for slot in ((0,a),(1,b)):
                        d=slot_masks[slot];d[S]=d.get(S,0)|bits
            def unsupported(S,row):
                occupied={(side,v) for i in row for side,v in enumerate(arcs[i])}
                blocked={}
                for slot in occupied:
                    for T,bits in slot_masks.get(slot,{}).items():
                        if T!=S:blocked[T]=blocked.get(T,0)|bits
                bad=[]
                for T,bits in blocked.items():
                    for i,mask in support[T].items():
                        a,b=arcs[i]
                        if (0,a) not in occupied and (1,b) not in occupied and not(mask & ~bits):bad.append(i)
                return tuple(sorted(bad))
            return unsupported

        # Exhaustive direct catalogue comparisons, and enumeration of every
        # feasible degree cover on small synthetic instances with fallback.
        rng_pair=random.Random(316208); pair_checks=0; cover_checks=0; nonempty_cuts=0
        for n in range(2,6):
            test_arcs=list(itertools.product(range(n),repeat=2))
            for t in range(80):
                test_poles={S:[] for S in range(4)}
                for i in range(len(test_arcs)):test_poles[rng_pair.randrange(4)].append(i)
                test_cats={}
                for S,ix in test_poles.items():
                    if S==3 and t%2==0:test_cats[S]=None;continue
                    rows=[()]
                    for k in range(1,min(3,len(ix))+1):
                        for row in itertools.combinations(ix,k):
                            if len({test_arcs[i][0] for i in row})==len({test_arcs[i][1] for i in row})==k and rng_pair.randrange(3)==0:rows.append(row)
                    test_cats[S]=rows
                f=pair_conflicts(test_cats,test_arcs)
                for S,rows in test_cats.items():
                    if rows is None:continue
                    for row in rows:
                        tails={test_arcs[i][0] for i in row};heads={test_arcs[i][1] for i in row}
                        want=set()
                        for T,other in test_cats.items():
                            if S==T or other is None:continue
                            supported_arcs={i for q in other for i in q}
                            compatible={i for q in other if all(test_arcs[j][0] not in tails and test_arcs[j][1] not in heads for j in q) for i in q}
                            want.update(i for i in supported_arcs-compatible if test_arcs[i][0] not in tails and test_arcs[i][1] not in heads)
                        got=set(f(S,row));assert got==want
                        pair_checks+=1;nonempty_cuts+=bool(got)
                for perm in itertools.permutations(range(n)):
                    selected={a*n+b for a,b in enumerate(perm)}
                    if any(rows is not None and tuple(sorted(selected.intersection(test_poles[S]))) not in rows for S,rows in test_cats.items()):continue
                    for S,rows in test_cats.items():
                        if rows is not None:
                            assert not (selected & set(f(S,tuple(sorted(selected.intersection(test_poles[S]))))))
                    cover_checks+=1
        assert nonempty_cuts>0 and cover_checks>0
        (out/"pair-support-controls.json").write_text(json.dumps(dict(row_comparisons=pair_checks,nonempty_cut_rows=nonempty_cuts,feasible_covers=cover_checks,seed=316208),indent=2)+"\n")

        # Integration regression after ALL synthetic controls: the modular helper
        # must remain callable and execute real pruning. A same-pole triple
        # with spans 4,-6,-12 is neutral; a nonneutral pair cannot survive.
        assert callable(modular_supported)
        smoke_pair=[(1,5),(4,2)]
        smoke_triple=[(8,12),(13,7),(16,4)]
        assert sum(fractions.Fraction(1,b-a) for a,b in smoke_triple)==0
        assert modular_prune(smoke_pair)[0]==[]
        assert modular_prune(smoke_triple)[0]==sorted(smoke_triple)
        (out/"modular-integration-controls.json").write_text(json.dumps(dict(non_neutral_pair_pruned=True,neutral_triple_preserved=True,checked_after_pair_controls=True),indent=2)+"\n")

        def pair_screen(cats,arcs,poles,rt,rh):
            ti={a:j for j,a in enumerate(rt)};hi={b:j for j,b in enumerate(rh)}
            xy=[(ti[a],hi[b]) for a,b in arcs]
            fallback={i for S,ix in poles.items() if cats[S] is None for i in ix}
            active=fallback|{i for rows in cats.values() if rows is not None for row in rows for i in row}
            audit=[];cut_candidates=[]
            for iteration in range(2):
                unsupported=pair_conflicts(cats,arcs)
                graph=np.zeros((len(rt),len(rh)),dtype=bool)
                for i in active:graph[xy[i]]=True
                next_active=set(fallback);rejected=[];tested=0;cut_candidates=[];next_cats={}
                for S,ix in sorted(poles.items()):
                    rows=cats[S]
                    if rows is None:next_cats[S]=None;continue
                    external=graph.copy()
                    for i in ix:external[xy[i]]=False
                    keep=[]
                    for row in rows:
                        assert set(row)<=active
                        used_t={xy[i][0] for i in row};used_h={xy[i][1] for i in row}
                        assert len(used_t)==len(row)==len(used_h)
                        ts=[j for j in range(len(rt)) if j not in used_t]
                        hs=[j for j in range(len(rh)) if j not in used_h]
                        bad=unsupported(S,row)
                        assert set(bad)<=active and not set(bad).intersection(fallback)
                        conditional=external.copy() if bad else external
                        for i in bad:conditional[xy[i]]=False
                        tested+=1
                        if has_matching(conditional,ts,hs):
                            keep.append(row);next_active.update(row)
                            if bad:cut_candidates.append((S,row,bad))
                        else:rejected.append([S,list(row)])
                        if tested%100==0:renew_if_due()
                    next_cats[S]=keep
                assert fallback<=next_active<=active
                audit.append(dict(iteration=iteration+1,input_active_arcs=len(active),output_active_arcs=len(next_active),tested_rows=tested,rejected_rows=rejected,removed_arc_indices=sorted(active-next_active),candidate_cut_groups=len(cut_candidates),candidate_cut_literals=sum(len(x[2]) for x in cut_candidates)))
                cats=next_cats
                if next_active==active and not rejected:break
                active=next_active
            # Every retained implication is sound, even if the catalogue
            # shrank further in the last round. Prefer larger implications;
            # budget limits only redundant cuts, never feasibility.
            cuts={};literals=0
            for S,row,bad in sorted(cut_candidates,key=lambda x:(-len(x[2]),x[0],x[1])):
                if len(cuts)>=6000:break
                if literals+len(bad)>200000:continue
                cuts[S,row]=bad;literals+=len(bad)
            return cats,cuts,dict(rounds=audit,selected_cut_groups=len(cuts),selected_cut_literals=literals,selected_cuts=[[S,list(row),list(bad)] for (S,row),bad in sorted(cuts.items())])
        def arc_pair_cuts(cats,arcs,poles,tick=lambda:None):
            active={i for S,ix in poles.items() if cats[S] is None for i in ix}
            active.update(i for rows in cats.values() if rows is not None for row in rows for i in row)
            by_slot=collections.defaultdict(int)
            pole_of={i:S for S,ix in poles.items() for i in ix}
            for i in active:
                a,b=arcs[i];by_slot[0,a]|=1<<i;by_slot[1,b]|=1<<i
            forbidden=pair_conflicts(cats,arcs);intersection={};tested=0
            for S,rows in sorted(cats.items()):
                if rows is None:continue
                for row in rows:
                    bad=0
                    for i in row:
                        a,b=arcs[i];bad|=by_slot[0,a]|by_slot[1,b]
                    for j in forbidden(S,row):bad|=1<<j
                    for i in row:intersection[i]=intersection.get(i,bad)&bad
                    tested+=1
                    if tested%100==0:tick()
            pairs=set()
            for i,bits in intersection.items():
                a,b=arcs[i];bits &= ~(by_slot[0,a]|by_slot[1,b])
                while bits:
                    bit=bits&-bits;bits-=bit;j=bit.bit_length()-1
                    if pole_of[i]!=pole_of[j]:pairs.add((min(i,j),max(i,j)))
            return sorted(pairs),tested

        def arc_pair_controls():
            rr=random.Random(31620822);checks=0;cover_checks=0;cuts=0;fallback_cuts=0
            for n in range(2,6):
                aa=list(itertools.product(range(n),repeat=2))
                slots=lambda row:{(d,v) for i in row for d,v in enumerate(aa[i])}
                for trial in range(40):
                    pp={S:[] for S in range(4)}
                    for i in range(len(aa)):pp[rr.randrange(4)].append(i)
                    cc={}
                    for S,ix in pp.items():
                        if S==3 and trial%2==0:cc[S]=None;continue
                        cc[S]=[()]
                        for k in range(1,min(3,len(ix))+1):
                            for row in itertools.combinations(ix,k):
                                if len(slots(row))==2*k and rr.randrange(3)==0:cc[S].append(row)
                    options={i:([q for q in cc[S] if i in q] if cc[S] is not None else [(i,)]) for S,ix in pp.items() for i in ix}
                    pos={i:S for S,ix in pp.items() for i in ix}
                    want=set()
                    for i,j in itertools.combinations(range(len(aa)),2):
                        S,T=pos[i],pos[j]
                        if S==T or (cc[S] is None and cc[T] is None) or not options[i] or not options[j] or slots((i,))&slots((j,)):continue
                        if all(slots(u)&slots(v) for u in options[i] for v in options[j]):want.add((i,j))
                        checks+=1
                    got=set(arc_pair_cuts(cc,aa,pp)[0]);assert got==want,(got-want,want-got)
                    cuts+=len(got);fallback_cuts+=sum(cc[pos[i]] is None or cc[pos[j]] is None for i,j in got)
                    for perm in itertools.permutations(range(n)):
                        chosen={a*n+b for a,b in enumerate(perm)}
                        if any(rows is not None and tuple(sorted(chosen.intersection(pp[S]))) not in rows for S,rows in cc.items()):continue
                        assert all(not({i,j}<=chosen) for i,j in got);cover_checks+=1
            assert cuts>0 and fallback_cuts>0 and cover_checks>0
            return dict(exact_pair_comparisons=checks,nontrivial_incompatibilities=cuts,fallback_arc_incompatibilities=fallback_cuts,feasible_covers=cover_checks,seed=31620822)
        ap_controls=arc_pair_controls()
        assert ap_controls==dict(exact_pair_comparisons=6406,nontrivial_incompatibilities=2082,fallback_arc_incompatibilities=319,feasible_covers=487,seed=31620822)
        (out/"arc-pair-controls.json").write_text(json.dumps(ap_controls,indent=2)+"\n")
        assert callable(modular_supported)
        assert modular_prune(smoke_pair)[0]==[]
        assert modular_prune(smoke_triple)[0]==sorted(smoke_triple)

        def conditional_support(groups,m,target):
            choices=[{0}|{w%m for _,w in g} for g in groups]
            pref=[1]
            for rs in choices:pref.append(reachable(pref[-1],rs,m))
            if not (pref[-1]>>(target%m))&1:return False,set()
            suff=[0]*(len(groups)+1);suff[-1]=1
            for j in range(len(groups)-1,-1,-1):
                suff[j]=reachable(suff[j+1],choices[j],m)
            keep=set()
            for j,g in enumerate(groups):
                neg=sum(1<<((-r)%m) for r in range(m) if (suff[j+1]>>r)&1)
                for i,w in g:
                    if pref[j]&rotate(neg,target-w,m):keep.add(i)
            return True,keep

        def conditional_modular_cuts(cats,arcs,poles,incompatible,moduli,tick=lambda:None,external_limit=60):
            active={i for S,ix in poles.items() if cats[S] is None for i in ix}
            active.update(i for rows in cats.values() if rows is not None for row in rows for i in row)
            by_slot=collections.defaultdict(set)
            for i in active:
                a,b=arcs[i];by_slot[0,a].add(i);by_slot[1,b].add(i)
            conflict=collections.defaultdict(set)
            for i,j in incompatible:conflict[i].add(j);conflict[j].add(i)
            lookup={e:i for i,e in enumerate(arcs) if i in active}
            for i in active:
                a,b=arcs[i];conflict[i].update(by_slot[0,a]|by_slot[1,b]);conflict[i].discard(i)
                if (b,a) in lookup:conflict[i].add(lookup[b,a])
            pairs=set();unary=set();records=[];tested=0
            for S,ix in sorted(poles.items()):
                if cats[S] is not None:continue
                ids=set(ix);L=math.lcm(*(abs(arcs[i][1]-arcs[i][0]) for i in ix))
                span={i:abs(arcs[i][1]-arcs[i][0]) for i in ix}
                weight={i:L//(arcs[i][1]-arcs[i][0]) for i in ix}
                ms=moduli(set(span.values()))
                assert all(L%m==0 for m in ms)
                triggers=set().union(*(conflict[j] for j in ix))-ids
                external=sorted(triggers,key=lambda i:(-len(conflict[i]&ids),i))[:external_limit]
                for i in sorted(ids)+external:
                    tested+=1
                    if tested%20==0:tick()
                    blocked=conflict[i]&ids
                    if i in ids:blocked=blocked|{j for j in ix if span[j]==span[i]}
                    allowed=ids-blocked
                    target=-weight[i] if i in ids else 0
                    events=[]
                    for m in ms:
                        by=collections.defaultdict(list)
                        for j in sorted(allowed):by[span[j]].append((j,weight[j]))
                        feasible,support=conditional_support(list(by.values()),m,target)
                        if not feasible:
                            unary.add(i);events.append(dict(modulus=m,impossible=True));break
                        removed=allowed-support
                        if removed:
                            events.append(dict(modulus=m,removed=sorted(removed)))
                            pairs.update((min(i,j),max(i,j)) for j in removed)
                            allowed=support
                    if events:records.append(dict(pole=S,trigger=i,blocked=sorted(blocked),target=str(target),steps=events))
            assert all(i<j and j not in conflict[i] for i,j in pairs)
            return sorted(pairs),sorted(unary),dict(tested_conditions=tested,records=records)

        def conditional_modular_controls():
            rng=random.Random(31620823);cases=0;tuples=0;nonzero=0;impossible=0
            for t in range(800):
                m=rng.randint(2,53);target=rng.randint(-80,80);gs=[];idx=0
                for j in range(rng.randint(0,7)):
                    w=rng.randint(1,200);g=[]
                    for sign in (-1,1):
                        if rng.randrange(4):g.append((idx,sign*w))
                        idx+=1
                    gs.append(g)
                brute=set();feasible=False
                for choice in itertools.product(*[[(None,0)]+g for g in gs]):
                    tuples+=1
                    if sum(w for _,w in choice)%m==target%m:
                        feasible=True;brute.update(i for i,w in choice if i is not None)
                assert conditional_support(gs,m,target)==(feasible,brute)
                cases+=1;nonzero+=target%m!=0;impossible+=not feasible
            assert nonzero and impossible
            return dict(cases=cases,enumerated_tuples=tuples,nonzero_targets=nonzero,impossible=impossible)

        def conditional_modular_integration():
            aa=[(0,4),(5,-1),(8,-4),(0,8),(10,-2),(16,-8)]
            pp={4:[0,1,2],8:[3,4,5]};cc={s:None for s in pp}
            pairs,unary,audit=conditional_modular_cuts(cc,aa,pp,[],moduli)
            assert (1,3) in pairs and (2,3) in pairs and not unary
            valid=0
            from fractions import Fraction
            for mask in range(1<<len(aa)):
                sel={i for i in range(len(aa)) if mask>>i&1}
                if len({aa[i][0] for i in sel})!=len(sel) or len({aa[i][1] for i in sel})!=len(sel):continue
                if any(sum(Fraction(1,aa[i][1]-aa[i][0]) for i in sel.intersection(ix)) for ix in pp.values()):continue
                valid+=1;assert not set(unary)&sel and all(not {i,j}<=sel for i,j in pairs)
            assert valid==3
            return dict(pairs=len(pairs),unary=len(unary),valid_exact_covers=valid)

        cm_controls=conditional_modular_controls()
        cm_integration=conditional_modular_integration()
        assert cm_controls==dict(cases=800,enumerated_tuples=98539,nonzero_targets=735,impossible=358)
        assert cm_integration==dict(pairs=4,unary=0,valid_exact_covers=3)
        (out/"conditional-modular-controls.json").write_text(json.dumps(dict(residue_dp=cm_controls,integration=cm_integration),indent=2)+"\n")
        def conditional_degree_support(arcs,rt,rh,active,pairs,unary,tick=lambda:None):
            # Relaxation after selecting i: keep only compatible residual degree arcs.
            # A matched edge is supported; every other supported edge must lie on an
            # alternating cycle. Contract matching edges and test strong components.
            from scipy.sparse.csgraph import connected_components
            n=len(rt);assert n==len(rh) and n>=1
            ti={a:k for k,a in enumerate(rt)};hi={b:k for k,b in enumerate(rh)}
            xy=[(ti[a],hi[b]) for a,b in arcs]
            assert len(xy)==len(set(xy))
            lookup={e:i for i,e in enumerate(arcs)}
            active=set(active)-set(unary)
            old={tuple(sorted((i,j))) for i,j in pairs}
            conflicts=collections.defaultdict(set)
            for i,j in old:
                conflicts[i].add(j);conflicts[j].add(i)
            graph=np.zeros((n,n),dtype=bool)
            ids=np.full((n,n),-1,dtype=int)
            for i in active:graph[xy[i]]=True;ids[xy[i]]=i
            new=set();bad=[];tested=0;unsupported=0
            for i in sorted(active):
                t,h=xy[i];a,b=arcs[i]
                ts=[k for k in range(n) if k!=t];hs=[k for k in range(n) if k!=h]
                residual=graph.copy()
                blocked=conflicts[i]&active
                rev=lookup.get((b,a))
                if rev is not None and rev!=i:blocked=blocked|{rev}
                for j in blocked:residual[xy[j]]=False
                sub=residual[np.ix_(ts,hs)]
                tested+=1
                if ts:
                    match=maximum_bipartite_matching(csr_matrix(sub),perm_type="column")
                    if np.any(match<0):bad.append(i)
                    else:
                        inverse=np.empty(len(match),dtype=int);inverse[match]=np.arange(len(match))
                        _,labels=connected_components(csr_matrix(sub[:,match]),directed=True,connection="strong")
                        # Column k in sub[:,match] is matched to row k.
                        mask=sub & (labels[:,None]!=labels[inverse][None,:])
                        for j in ids[np.ix_(ts,hs)][mask]:
                            j=int(j);assert j in active and j!=i
                            p=tuple(sorted((i,j)))
                            assert p not in old
                            new.add(p);unsupported+=1
                if tested%50==0:tick()
            tick()
            return sorted(new),bad,dict(tested_conditions=tested,unsupported_directed=unsupported)

        def conditional_degree_controls():
            rng=random.Random(31620824);cases=0;checks=0;feasible=0;unary_count=0;cut_count=0
            for n in range(1,7):
                for _ in range(80):
                    rt=list(range(n));rh=list(range(n))
                    arcs=[(a,b) for a in rt for b in rh if rng.randrange(4)!=0]
                    active={i for i in range(len(arcs)) if rng.randrange(8)!=0}
                    unary={i for i in active if rng.randrange(12)==0}
                    old={(i,j) for i,j in itertools.combinations(sorted(active),2) if rng.randrange(40)==0}
                    live=active-unary;loc={e:i for i,e in enumerate(arcs)}
                    matchings=[]
                    for p in itertools.permutations(rh):
                        if all((a,b) in loc and loc[a,b] in live for a,b in zip(rt,p)):
                            matchings.append({loc[a,b] for a,b in zip(rt,p)})
                    want_bad=[];want_pairs=set()
                    for i in sorted(live):
                        a,b=arcs[i];blocked={j for j in live if tuple(sorted((i,j))) in old or (j!=i and arcs[j]==(b,a))}
                        conditional=[m for m in matchings if i in m and not m&blocked]
                        if not conditional:want_bad.append(i)
                        else:
                            support=set.union(*conditional)
                            for j in live-blocked-support:
                                c,d=arcs[j]
                                if c!=a and d!=b:want_pairs.add(tuple(sorted((i,j))))
                        checks+=1
                    got,gb,_=conditional_degree_support(arcs,rt,rh,active,old,unary)
                    assert got==sorted(want_pairs) and gb==want_bad,(n,arcs,got,want_pairs,gb,want_bad)
                    for m in matchings:
                        if any(i in m and j in m for i,j in old):continue
                        if any(i!=j and arcs[i]==arcs[j][::-1] for i,j in itertools.combinations(m,2)):continue
                        assert not m&set(gb) and all(not(i in m and j in m) for i,j in got)
                        feasible+=1
                    cases+=1;unary_count+=len(gb);cut_count+=len(got)
            return dict(cases=cases,conditional_comparisons=checks,valid_exact_degree_covers=feasible,unary=unary_count,pair_cuts=cut_count)
        cd_controls=conditional_degree_controls()
        assert cd_controls==dict(cases=480,conditional_comparisons=4417,valid_exact_degree_covers=1757,unary=1342,pair_cuts=4988)
        (out/"conditional-degree-controls.json").write_text(json.dumps(cd_controls,indent=2)+"\n")

        def conditional_propagation(cats,arcs,poles,rt,rh,pairs,unary,tick=lambda:None,round_limit=4,known_positive=()):
            # All operations are on exact arc-index bitsets, never numeric tolerances.
            # A selected trigger forces every slot to retain at least one option.
            # Complete poles must have one surviving row containing all forced arcs.
            # Fallback poles are not assumed enumerated.
            def ids(bits):
                while bits:
                    bit=bits&-bits;bits-=bit;yield bit.bit_length()-1
            def mask(seq):
                ans=0
                for i in seq:ans|=1<<i
                return ans
            universe=mask(i for S,ix in poles.items() if cats[S] is None for i in ix)
            universe|=mask(i for rows in cats.values() if rows is not None for row in rows for i in row)
            universe&=~mask(unary)
            slots={(0,a):0 for a in rt}|{(1,b):0 for b in rh}
            for i in ids(universe):
                a,b=arcs[i];slots[0,a]|=1<<i;slots[1,b]|=1<<i
            lookup={e:i for i,e in enumerate(arcs)}
            conflicts=[0]*len(arcs)
            for i in ids(universe):
                a,b=arcs[i]
                conflicts[i]=(slots[0,a]|slots[1,b])&~(1<<i)
                if (b,a) in lookup:conflicts[i]|=1<<lookup[b,a]
            for i,j in pairs:
                conflicts[i]|=1<<j;conflicts[j]|=1<<i
            catalog=[(mask(ix),[mask(row) for row in cats[S]]) for S,ix in sorted(poles.items()) if cats[S] is not None]
            # Certified implications u -> v also yield not-v -> not-u.
            forward=[0]*len(arcs);backward=[0]*len(arcs)
            for u,v in known_positive:
                forward[u]|=1<<v;backward[v]|=1<<u
            antecedents=mask(u for u,v in known_positive)
            consequents=mask(v for u,v in known_positive)
            old=set(pairs);old_positive=set(known_positive)
            new=set();positive=set();dead=[];tested=0;passes=0
            for i in ids(universe):
                forced=1<<i;initial=universe&~conflicts[i];allowed=initial;ok=True
                for _ in range(round_limit):
                    before=(allowed,forced);passes+=1
                    for j in ids(forced&antecedents):forced|=forward[j]
                    for j in ids(consequents&~allowed):allowed&=~backward[j]
                    if forced&~allowed:ok=False;break
                    for pm,rows in catalog:
                        required=forced&pm
                        support=0;exists=False
                        for row in rows:
                            if row&~allowed or row&required!=required:continue
                            exists=True;support|=row
                        if not exists:ok=False;break
                        allowed&=~pm|support
                    if not ok:break
                    for sm in slots.values():
                        options=sm&allowed
                        if not options:ok=False;break
                        if options&(options-1)==0:forced|=options
                    if not ok:break
                    # Every newly forced arc forbids its incompatible neighbors.
                    for j in ids(forced):allowed&=~conflicts[j]
                    if forced&~allowed:ok=False;break
                    if (allowed,forced)==before:break
                if not ok:dead.append(i)
                else:
                    for j in ids(initial&~allowed):
                        ij=(min(i,j),max(i,j))
                        if i!=j and ij not in old:new.add(ij)
                    for j in ids(forced&~(1<<i)):
                        if (i,j) not in old_positive:positive.add((i,j))
                tested+=1
                if tested%20==0:tick()
            return sorted(new),sorted(positive),dead,dict(tested_conditions=tested,passes=passes,round_limit=round_limit)

        def residual_matching_refine(arcs,rt,rh,allowed,forced):
            # Necessary relaxation: the remaining degree slots must admit a
            # perfect bipartite matching. Contract one such matching. An
            # unmatched edge can occur iff its contracted endpoints share an
            # SCC; a matched edge is mandatory iff its SCC has size one.
            # Both assertions follow from the alternating-cycle decomposition
            # of the symmetric difference of two perfect matchings.
            from scipy.sparse.csgraph import connected_components
            chosen=[i for i in range(len(arcs)) if forced>>i&1]
            used_t={arcs[i][0] for i in chosen};used_h={arcs[i][1] for i in chosen}
            if forced&~allowed or len(used_t)!=len(chosen) or len(used_h)!=len(chosen):
                return False,allowed,forced
            ts=[a for a in rt if a not in used_t];hs=[b for b in rh if b not in used_h]
            assert len(ts)==len(hs)
            ti={a:j for j,a in enumerate(ts)};hi={b:j for j,b in enumerate(hs)}
            n=len(ts);graph=np.zeros((n,n),dtype=bool)
            edges={}
            for i,(a,b) in enumerate(arcs):
                if not(allowed>>i&1) or forced>>i&1:continue
                if a not in ti or b not in hi:
                    allowed&=~(1<<i);continue
                t,h=ti[a],hi[b]
                assert (t,h) not in edges
                edges[t,h]=i;graph[t,h]=True
            if not n:return True,allowed,forced
            match=maximum_bipartite_matching(csr_matrix(graph),perm_type="column")
            if np.any(match<0):return False,allowed,forced
            inv=np.empty(n,dtype=int);inv[match]=np.arange(n)
            _,labels=connected_components(csr_matrix(graph[:,match]),directed=True,connection="strong")
            sizes=np.bincount(labels)
            for (t,h),i in edges.items():
                if labels[t]!=labels[inv[h]]:allowed&=~(1<<i)
                elif h==match[t] and sizes[labels[t]]==1:forced|=1<<i
            assert not forced&~allowed
            return True,allowed,forced

        def residual_matching_refine_controls():
            # Compare the actual support union and mandatory intersection
            # with brute-force enumeration, including arbitrary fixed edges.
            rng=random.Random(31620828);cases=feasible=checked=0
            for n in range(1,6):
                aa=list(itertools.product(range(n),repeat=2))
                for _ in range(80):
                    allowed=sum(1<<i for i in range(len(aa)) if rng.randrange(3)!=0)
                    forced=sum(1<<i for i in range(len(aa)) if allowed>>i&1 and rng.randrange(12)==0)
                    covers=[]
                    for p in itertools.permutations(range(n)):
                        sel=sum(1<<(a*n+b) for a,b in enumerate(p))
                        if not sel&~allowed and not forced&~sel:covers.append(sel)
                    ok,got_all,got_must=residual_matching_refine(aa,list(range(n)),list(range(n)),allowed,forced)
                    assert ok==bool(covers)
                    if covers:
                        union=0;intersection=allowed
                        for sel in covers:union|=sel;intersection&=sel
                        assert got_all==union and got_must==intersection
                        feasible+=1;checked+=len(covers)
                    cases+=1
            assert feasible and checked
            return dict(cases=cases,feasible_instances=feasible,enumerated_covers=checked)
        matching_controls=residual_matching_refine_controls()
        (out/"row-matching-controls.json").write_text(json.dumps(matching_controls,indent=2)+"\n")

        def fallback_refine(groups,ms,allowed,forced):
            # A pole is a sum of integer weights L/(b-a) with at most one
            # orientation per unordered pair. The forced arcs contribute
            # their exact weight; each remaining pair contributes 0 or one
            # surviving signed weight. For every modulus dividing L, a true
            # zero row has a reachable target and all its arcs have support.
            # No incomplete catalogue is assumed exhaustive.
            if forced&~allowed:return False,allowed
            target=0;free=[]
            for group in groups:
                required=[(i,w) for i,w in group if forced>>i&1]
                if len(required)>1:return False,allowed
                if required:
                    i,w=required[0];target-=w
                    for j,_ in group:
                        if j!=i:allowed&=~(1<<j)
                else:free.append(group)
            for m in ms:
                gs=[[(i,w) for i,w in g if allowed>>i&1] for g in free]
                ok,support=conditional_support(gs,m,target)
                if not ok:return False,allowed
                keep=forced
                for i in support:keep|=1<<i
                allowed&=keep
            return True,allowed

        def fallback_controls():
            # Independently enumerate every permitted orientation choice for
            # small poles, compare single-modulus support exactly, and check
            # that chained projections preserve every exact zero completion.
            rng=random.Random(31620829);cases=tuples=exact_rows=impossible=0
            for _ in range(600):
                spans=rng.sample(list(range(1,25)),rng.randint(1,7))
                L=math.lcm(*spans);groups=[];index=0
                for d in spans:
                    g=[]
                    for eps in (-1,1):
                        if rng.randrange(4):g.append((index,eps*(L//d)))
                        index+=1
                    groups.append(g)
                allowed=sum(1<<i for g in groups for i,w in g if rng.randrange(4))
                forced=sum(1<<i for g in groups for i,w in g if allowed>>i&1 and rng.randrange(9)==0)
                choices=[]
                for choice in itertools.product(*[[(None,0)]+g for g in groups]):
                    selected=sum(1<<i for i,w in choice if i is not None)
                    if selected&~allowed or forced&~selected:continue
                    choices.append((selected,sum(w for i,w in choice)));tuples+=1
                ms=sorted(moduli(spans),reverse=True)[:4]
                assert all(L%m==0 for m in ms)
                for m in ms:
                    rows=[a for a,w in choices if w%m==0]
                    ok,support=fallback_refine(groups,[m],allowed,forced)
                    assert ok==bool(rows)
                    if rows:
                        union=0
                        for a in rows:union|=a
                        assert support==union
                exact=[a for a,w in choices if w==0]
                ok,support=fallback_refine(groups,ms,allowed,forced)
                if exact:
                    assert ok and all(not(a&~support) for a in exact)
                exact_rows+=len(exact);impossible+=not ok;cases+=1
            assert exact_rows and impossible
            return dict(cases=cases,enumerated_tuples=tuples,exact_rows_preserved=exact_rows,contradictions=impossible)
        fallback_tests=fallback_controls()
        (out/"fallback-row-modular-controls.json").write_text(json.dumps(fallback_tests,indent=2)+"\n")

        def fallback_exact_refine(groups,allowed,forced,limit=512):
            # Exact integer residual row catalogue by meet-in-the-middle.
            # Each unsigned span contributes zero or one orientation. A fixed
            # sum class stores both the union and intersection of its masks.
            # Matching complementary sums are a Cartesian product, so their
            # unions/intersections can be combined without materializing pairs.
            # Exceeding either half-product budget preserves the input masks.
            if forced&~allowed:return False,allowed,forced,True
            target=0;free=[]
            for group in groups:
                required=[(i,w) for i,w in group if forced>>i&1]
                if len(required)>1:return False,allowed,forced,True
                if required:target-=required[0][1]
                else:free.append([(0,0)]+[(w,1<<i) for i,w in group if allowed>>i&1])
            halves=[[],[]];sizes=[1,1]
            for g in sorted(free,key=len,reverse=True):
                h=0 if sizes[0]<=sizes[1] else 1
                sizes[h]*=len(g)
                if sizes[h]>limit:return True,allowed,forced,False
                halves[h].append(g)
            def summaries(gs):
                ans={}
                for row in itertools.product(*gs):
                    w=sum(q for q,b in row);bits=sum(b for q,b in row)
                    if w in ans:
                        u,c=ans[w];ans[w]=(u|bits,c&bits)
                    else:ans[w]=(bits,bits)
                return ans
            left,right=map(summaries,halves)
            union=0;common=None
            for w,(u,c) in left.items():
                other=right.get(target-w)
                if other is None:continue
                v,d=other;union|=u|v
                both=c|d;common=both if common is None else common&both
            if common is None:return False,allowed,forced,True
            return True,forced|union,forced|common,True

        def exact_residual_controls():
            # Independent direct Cartesian enumeration, including both
            # orientation conflicts and a deliberately exhausted budget.
            rng=random.Random(31620830);cases=tuples=exact_rows=impossible=skips=0
            for _ in range(600):
                spans=rng.sample(list(range(1,30)),rng.randint(1,8));L=math.lcm(*spans);groups=[]
                for j,d in enumerate(spans):
                    groups.append([(2*j+k,e*(L//d)) for k,e in enumerate((-1,1)) if rng.randrange(4)])
                allowed=sum(1<<i for g in groups for i,w in g if rng.randrange(4))
                forced=sum(1<<i for g in groups for i,w in g if allowed>>i&1 and rng.randrange(9)==0)
                rows=[]
                for choice in itertools.product(*[[(None,0)]+g for g in groups]):
                    a=sum(1<<i for i,w in choice if i is not None)
                    if a&~allowed or forced&~a:continue
                    tuples+=1
                    if sum(w for i,w in choice)==0:rows.append(a)
                ok,u,c,checked=fallback_exact_refine(groups,allowed,forced)
                assert checked and ok==bool(rows)
                if rows:
                    union=0;common=rows[0]
                    for a in rows:union|=a;common&=a
                    assert (u,c)==(union,common)
                else:impossible+=1
                ok,u,c,checked=fallback_exact_refine(groups,allowed,forced,1)
                if not checked:assert (ok,u,c)==(True,allowed,forced);skips+=1
                exact_rows+=len(rows);cases+=1
            assert exact_rows and impossible and skips
            return dict(cases=cases,enumerated_tuples=tuples,exact_rows=exact_rows,contradictions=impossible,budget_skips=skips)
        exact_tests=exact_residual_controls()
        (out/"exact-residual-controls.json").write_text(json.dumps(exact_tests,indent=2)+"\n")

        def bounded_exact_rows(groups,allowed,forced,limit=256):
            # Return every exact row, or None for an incomplete enumeration.
            # A skipped catalogue is never interpreted as an empty one.
            if forced&~allowed:return []
            opts=[];size=1
            for group in groups:
                required=[(i,w) for i,w in group if forced>>i&1]
                if len(required)>1:return []
                choices=required or [(None,0)]+[(i,w) for i,w in group if allowed>>i&1]
                size*=len(choices)
                if size>limit:return None
                opts.append(choices)
            return [sum(1<<i for i,w in choice if i is not None)
                    for choice in itertools.product(*opts) if sum(w for i,w in choice)==0]

        def coupled_rows(left,right,conflicts,limit=4096):
            # Every actual cap supplies a compatible pair of exact pole rows.
            # Cross-pole conflicts are necessary pairwise exclusions (degree,
            # opposite orientation or earlier certified arc incompatibility).
            if len(left)*len(right)>limit:return None
            union=0;common=None
            for a in left:
                bad=0;bits=a
                while bits:
                    bit=bits&-bits;bits-=bit;bad|=conflicts[bit.bit_length()-1]
                for b in right:
                    if bad&b:continue
                    both=a|b;union|=both
                    common=both if common is None else common&both
            return (common is not None,union,0 if common is None else common)

        def coupled_controls():
            rng=random.Random(31620831);cases=tuples=feasible=dead=skips=0
            for _ in range(600):
                groups=[[],[]];n=0
                for side in range(2):
                    for j in range(rng.randint(1,4)):
                        w=rng.randint(1,4);g=[]
                        for sign in (-1,1):
                            if rng.randrange(4):g.append((n,sign*w));n+=1
                        groups[side].append(g)
                masks=[sum(1<<i for g in gs for i,w in g) for gs in groups]
                allowed=sum(1<<i for i in range(n) if rng.randrange(5))
                forced=sum(1<<i for i in range(n) if allowed>>i&1 and rng.randrange(13)==0)
                conflicts=[0]*n;badpairs=[]
                for i in range(n):
                    for j in range(i+1,n):
                        if masks[0]>>i&1 and masks[1]>>j&1 and rng.randrange(5)==0:
                            conflicts[i]|=1<<j;conflicts[j]|=1<<i;badpairs.append((i,j))
                rows=[bounded_exact_rows(gs,allowed&m,forced&m) for gs,m in zip(groups,masks)]
                assert all(x is not None for x in rows)
                got=coupled_rows(*rows,conflicts)
                expected=[]
                for choice in itertools.product(*[[(None,0)]+g for gs in groups for g in gs]):
                    bits=sum(1<<i for i,w in choice if i is not None)
                    if bits&~allowed or forced&~bits:continue
                    tuples+=1
                    if sum(w for i,w in choice[:len(groups[0])]) or sum(w for i,w in choice[len(groups[0]):]):continue
                    if any(bits>>i&1 and bits>>j&1 for i,j in badpairs):continue
                    expected.append(bits)
                if expected:
                    union=0;common=expected[0]
                    for a in expected:union|=a;common&=a
                    assert got==(True,union,common);feasible+=len(expected)
                else:assert got==(False,0,0);dead+=1
                if coupled_rows(*rows,conflicts,limit=0) is None:skips+=1
                cases+=1
            assert bounded_exact_rows([[(0,1),(1,-1)]],3,0,limit=1) is None
            assert coupled_rows([0,1],[0,2],[2,1],limit=3) is None
            assert feasible and dead and skips
            return dict(cases=cases,enumerated_tuples=tuples,feasible_pairs=feasible,contradictions=dead,budget_skips=skips)
        coupled_tests=coupled_controls()
        (out/"coupled-fallback-controls.json").write_text(json.dumps(coupled_tests,indent=2)+"\n")

        def mitm_exact_rows(groups,allowed,forced,half_limit=1024,row_limit=256):
            # Exhaust both halves, or return None without inference.
            if forced&~allowed:return []
            opts=[]
            for group in groups:
                required=[(i,w) for i,w in group if forced>>i&1]
                if len(required)>1:return []
                choices=required or [(None,0)]+[(i,w) for i,w in group if allowed>>i&1]
                opts.append(choices)
            halves=[[],[]];sizes=[1,1]
            for choices in sorted(opts,key=len,reverse=True):
                h=0 if sizes[0]<=sizes[1] else 1
                sizes[h]*=len(choices)
                if sizes[h]>half_limit:return None
                halves[h].append(choices)
            def catalogue(gs):
                out=collections.defaultdict(list)
                for row in itertools.product(*gs):
                    out[sum(w for i,w in row)].append(sum(1<<i for i,w in row if i is not None))
                return out
            left,right=map(catalogue,halves);rows=[]
            for w,ls in left.items():
                rs=right.get(-w,())
                if len(rows)+len(ls)*len(rs)>row_limit:return None
                rows.extend(a|b for a in ls for b in rs)
            return sorted(rows)

        def bitset_coupled_rows(left,right,conflicts):
            # For each left row use a bitset of compatible right rows. A row is
            # retained iff it has at least one compatible partner.
            membership=collections.defaultdict(int)
            for k,b in enumerate(right):
                bits=b
                while bits:
                    bit=bits&-bits;bits-=bit;membership[bit.bit_length()-1]|=1<<k
            allright=(1<<len(right))-1;live_right=0;u=0;common_left=None
            for a in left:
                bad=0;bits=a
                while bits:
                    bit=bits&-bits;bits-=bit;bad|=conflicts[bit.bit_length()-1]
                incompatible=0
                while bad:
                    bit=bad&-bad;bad-=bit;incompatible|=membership.get(bit.bit_length()-1,0)
                partners=allright&~incompatible
                if partners:
                    live_right|=partners;u|=a
                    common_left=a if common_left is None else common_left&a
            if common_left is None:return False,0,0
            common_right=None
            while live_right:
                bit=live_right&-live_right;live_right-=bit;b=right[bit.bit_length()-1]
                u|=b;common_right=b if common_right is None else common_right&b
            return True,u,common_left|common_right

        def mitm_controls():
            rng=random.Random(31620832);cases=tuples=feasible=dead=skips=wide=0
            for _ in range(600):
                groups=[[],[]];n=0
                for side in range(2):
                    for j in range(rng.randint(1,6)):
                        w=rng.randint(1,8);g=[]
                        for sign in (-1,1):
                            if rng.randrange(4):g.append((n,sign*w));n+=1
                        groups[side].append(g)
                masks=[sum(1<<i for g in gs for i,w in g) for gs in groups]
                allowed=sum(1<<i for i in range(n) if rng.randrange(5))
                forced=sum(1<<i for i in range(n) if allowed>>i&1 and rng.randrange(13)==0)
                conflicts=[0]*n;badpairs=[]
                for i in range(n):
                    for j in range(i+1,n):
                        if masks[0]>>i&1 and masks[1]>>j&1 and rng.randrange(5)==0:
                            conflicts[i]|=1<<j;conflicts[j]|=1<<i;badpairs.append((i,j))
                expected=[]
                for gs,m in zip(groups,masks):
                    rows=[]
                    for choice in itertools.product(*[[(None,0)]+g for g in gs]):
                        bits=sum(1<<i for i,w in choice if i is not None)
                        if bits&~(allowed&m) or forced&m&~bits:continue
                        tuples+=1
                        if sum(w for i,w in choice)==0:rows.append(bits)
                    expected.append(sorted(rows))
                    tiny=mitm_exact_rows(gs,allowed&m,forced&m,half_limit=1,row_limit=0)
                    if tiny is None:skips+=1
                    else:assert tiny==sorted(rows)
                rows=[mitm_exact_rows(gs,allowed&m,forced&m) for gs,m in zip(groups,masks)]
                assert rows==expected
                got=bitset_coupled_rows(*rows,conflicts)
                pairs=[a|b for a in expected[0] for b in expected[1] if not any((a|b)>>i&1 and (a|b)>>j&1 for i,j in badpairs)]
                if pairs:
                    u=0;c=pairs[0]
                    for a in pairs:u|=a;c&=a
                    assert got==(True,u,c);feasible+=len(pairs)
                else:assert got==(False,0,0);dead+=1
                cases+=1
            # Eight groups with powers of three have exactly one zero row, despite
            # 3^8 Cartesian choices; this is a strict gain over the old 256 cap.
            gs=[[(2*j,3**j),(2*j+1,-3**j)] for j in range(8)]
            assert mitm_exact_rows(gs,(1<<16)-1,0)==[0]
            assert mitm_exact_rows(gs,(1<<16)-1,0,half_limit=1) is None
            assert mitm_exact_rows(gs,(1<<16)-1,0,row_limit=0) is None
            # More than 4096 compatible pairs, a strict gain over the old pair cap.
            left=[i for i in range(128)];right=[i<<7 for i in range(128)]
            assert bitset_coupled_rows(left,right,[0]*14)==(True,(1<<14)-1,0)
            assert feasible and dead and skips
            return dict(cases=cases,enumerated_tuples=tuples,feasible_pairs=feasible,contradictions=dead,budget_skips=skips,wide_catalogue_fixture=True,wide_pair_fixture=True)
        mitm_tests=mitm_controls()
        assert mitm_tests==dict(cases=600,enumerated_tuples=29335,feasible_pairs=1152,contradictions=202,budget_skips=1148,wide_catalogue_fixture=True,wide_pair_fixture=True)
        (out/"mitm-coupled-controls.json").write_text(json.dumps(mitm_tests,indent=2)+"\n")

        def whole_row_propagation(cats,arcs,poles,rt,rh,pairs,unary,positive,prior_row_cuts,tick=lambda:None,row_limit=1024,round_limit=6,cut_limit=100000,stronger=False,previous=None,fallback=False,exact_fallback=False,coupled=False,wide_coupled=False,row_offset=0,diverse=False):
            # For a chosen COMPLETE pole row R, every feasible cap X extending R
            # has X intersect pole exactly R (including when R is empty).
            # Maintain forced subset X subset allowed. All cuts use the row
            # selector; no assertion is made about an incomplete catalogue.
            def ids(bits):
                while bits:
                    bit=bits&-bits;bits-=bit;yield bit.bit_length()-1
            def mask(seq):
                ans=0
                for i in seq:ans|=1<<i
                return ans
            universe=mask(i for S,ix in poles.items() if cats[S] is None for i in ix)
            universe|=mask(i for rows in cats.values() if rows is not None for row in rows for i in row)
            universe&=~mask(unary)
            slots={(0,a):0 for a in rt}|{(1,b):0 for b in rh}
            for i in ids(universe):
                a,b=arcs[i];slots[0,a]|=1<<i;slots[1,b]|=1<<i
            lookup={e:i for i,e in enumerate(arcs)}
            conflicts=[0]*len(arcs)
            for i in ids(universe):
                a,b=arcs[i];conflicts[i]=(slots[0,a]|slots[1,b])&~(1<<i)
                if (b,a) in lookup:conflicts[i]|=1<<lookup[b,a]
            for i,j in pairs:
                conflicts[i]|=1<<j;conflicts[j]|=1<<i
            fw=[0]*len(arcs);bw=[0]*len(arcs)
            for i,j in positive:fw[i]|=1<<j;bw[j]|=1<<i
            ant=mask(i for i,j in positive);con=mask(j for i,j in positive)
            cat=[(mask(ix),[mask(row) for row in cats[S]]) for S,ix in sorted(poles.items()) if cats[S] is not None]
            fallback_specs=[];fallback_cache={};fallback_calls=0;fallback_removed=0
            exact_cache={};exact_calls=exact_checked=exact_skipped=exact_negative=exact_positive=exact_dead=0
            coupled_cache={};coupled_catalogue_calls=coupled_checks=coupled_skips=coupled_negative=coupled_positive=coupled_dead=0
            if wide_coupled:assert coupled
            if coupled:assert exact_fallback
            if exact_fallback:assert fallback
            if fallback:
                assert stronger
                for S,ix in sorted(poles.items()):
                    if cats[S] is not None:continue
                    L=math.lcm(*(abs(arcs[i][1]-arcs[i][0]) for i in ix))
                    by=collections.defaultdict(list)
                    for i in ix:
                        d=arcs[i][1]-arcs[i][0]
                        by[abs(d)].append((i,L//d))
                    ms=sorted(moduli(by),reverse=True)[:4]
                    assert all(L%m==0 for m in ms)
                    fallback_specs.append((S,mask(ix),list(by.values()),ms))
            # Finite deterministic budget chooses long rows first, then small catalogues.
            # Unexamined rows are retained, never excluded by the budget.
            candidates=sorted(((-len(row),len(rows),S,tuple(row)) for S,rows in cats.items() if rows is not None for row in rows))
            assert 0<=row_offset<=len(candidates) and row_limit>=0
            if diverse:
                # Exclude the entire old prefix, then spread the new conditions
                # over different poles before revisiting any one pole.
                families=collections.defaultdict(list)
                for candidate in candidates[row_offset:]:families[candidate[2]].append(candidate)
                interleaved=sorted((rank,*candidate) for rows in families.values() for rank,candidate in enumerate(rows))
                selected=[q[1:] for q in interleaved[:row_limit]]
                assert not set(selected)&set(candidates[:row_offset])
                assert len(selected)==len(set(selected))
            else:selected=candidates[row_offset:row_offset+row_limit]
            records=[];tests=passes=neg=pos=dead=0
            previous={} if previous is None else previous
            for _,_,S,row in selected:
                old=previous.get((S,row),{})
                if old.get("dead"):continue
                forced=mask(row)|mask(old.get("positive",()))
                allowed=universe&~(mask(poles[S])&~mask(row))&~mask(prior_row_cuts.get((S,row),()))&~mask(old.get("negative",()))
                for j in ids(forced):allowed&=~conflicts[j]
                for j in ids(forced&ant):forced|=fw[j]
                for j in ids(con&~allowed):allowed&=~bw[j]
                initial,initial_forced=allowed,forced
                ok=not bool(forced&~allowed)
                for _ in range(round_limit):
                    if not ok:break
                    before=(allowed,forced);passes+=1
                    for j in ids(forced&ant):forced|=fw[j]
                    for j in ids(con&~allowed):allowed&=~bw[j]
                    if forced&~allowed:ok=False;break
                    for pm,rows in cat:
                        required=forced&pm
                        support=0;exists=False;common=pm
                        for q in rows:
                            if q&~allowed or q&required!=required:continue
                            exists=True;support|=q
                            if stronger:common&=q
                        if not exists:ok=False;break
                        allowed&=~pm|support
                        if stronger:forced|=common
                    if not ok:break
                    for sm in slots.values():
                        options=sm&allowed
                        if not options:ok=False;break
                        if options&(options-1)==0:forced|=options
                    if not ok:break
                    for j in ids(forced):allowed&=~conflicts[j]
                    if forced&~allowed:ok=False;break
                    if stronger:
                        ok,allowed,forced=residual_matching_refine(arcs,rt,rh,allowed,forced)
                        if not ok:break
                    if fallback:
                        for pole,pm,groups,ms in fallback_specs:
                            aa=allowed&pm;ff=forced&pm
                            if aa==universe&pm and not ff:continue
                            key=(pole,aa,ff)
                            if key not in fallback_cache:
                                if len(fallback_cache)>=20000:fallback_cache.clear()
                                fallback_cache[key]=fallback_refine(groups,ms,aa,ff)
                                fallback_calls+=1
                            possible,keep=fallback_cache[key]
                            if not possible:ok=False;break
                            fallback_removed+=(aa&~keep).bit_count()
                            allowed&=~pm|keep
                            if exact_fallback:
                                aa=allowed&pm;ff=forced&pm;ek=(pole,aa,ff)
                                if ek not in exact_cache and exact_calls<8192:
                                    exact_cache[ek]=fallback_exact_refine(groups,aa,ff)
                                    exact_calls+=1
                                if ek in exact_cache:
                                    possible,keep,must,checked=exact_cache[ek]
                                    exact_checked+=checked;exact_skipped+=not checked
                                    if not possible:ok=False;exact_dead+=1;break
                                    exact_negative+=(aa&~keep).bit_count();exact_positive+=(must&~ff).bit_count()
                                    allowed&=~pm|keep;forced|=must
                        if not ok:break
                    if coupled and coupled_checks<2048:
                        # Work from the current residual masks. Reusing a
                        # catalogue made earlier in this pass after further
                        # deductions only enlarges the possible pair set.
                        eligible=[]
                        for pole,pm,groups,ms in fallback_specs:
                            aa=allowed&pm;ff=forced&pm
                            if aa==universe&pm and not ff:continue
                            k=(pole,aa,ff)
                            if k not in coupled_cache and coupled_catalogue_calls<4096:
                                coupled_cache[k]=(mitm_exact_rows if wide_coupled else bounded_exact_rows)(groups,aa,ff)
                                coupled_catalogue_calls+=1
                            rows=coupled_cache.get(k)
                            if rows is None:continue
                            if not rows:ok=False;coupled_dead+=1;break
                            if len(rows)<=1 and not wide_coupled:continue
                            support=0;bad=0
                            for q in rows:support|=q
                            for i in ids(support):bad|=conflicts[i]
                            eligible.append((pole,pm,rows,support,bad))
                        if not ok:break
                        eligible.sort(key=lambda q:(len(q[2]),q[0]))
                        for j,(p,pm,left,ls,lb) in enumerate(eligible):
                            if coupled_checks>=2048 or not ok:break
                            for q,qm,right,rs,rb in eligible[j+1:]:
                                if coupled_checks>=2048:break
                                if not lb&rs:continue
                                result=(bitset_coupled_rows if wide_coupled else coupled_rows)(left,right,conflicts)
                                if result is None:coupled_skips+=1;continue
                                coupled_checks+=1
                                possible,keep,must=result
                                if not possible:ok=False;coupled_dead+=1;break
                                coupled_negative+=(allowed&(pm|qm)&~keep).bit_count()
                                coupled_positive+=(must&~forced).bit_count()
                                allowed&=~(pm|qm)|keep;forced|=must
                            if not ok:break
                        if not ok:break
                    if before==(allowed,forced):break
                tests+=1
                if tests%16==0:tick()
                if not ok:
                    records.append(dict(S=S,row=row,dead=True,negative=[],positive=[]));dead+=1
                else:
                    nn=list(ids(initial&~allowed))[:max(0,cut_limit-neg)]
                    pp=list(ids(forced&~initial_forced))[:max(0,cut_limit-pos)]
                    if nn or pp:records.append(dict(S=S,row=row,dead=False,negative=nn,positive=pp))
                    neg+=len(nn);pos+=len(pp)
            audit=dict(candidate_rows=len(candidates),tested_rows=tests,passes=passes,negative=neg,positive=pos,dead=dead,row_limit=row_limit,round_limit=round_limit,cut_limit=cut_limit)
            if diverse:
                audit.update(row_offset=row_offset,diverse_pole_round_robin=True,selected_poles=len({q[2] for q in selected}),selected_rows_sha256=sha(json.dumps([(q[2],q[3]) for q in selected],separators=(",",":")).encode()))
            if stronger:audit["row_intersection_and_residual_matching"]=True
            if fallback:audit.update(fallback_poles=len(fallback_specs),fallback_modular_calls=fallback_calls,fallback_modular_removed=fallback_removed,modulus_budget_per_pole=4)
            if exact_fallback:audit.update(exact_calls=exact_calls,exact_checked=exact_checked,exact_skipped=exact_skipped,exact_negative=exact_negative,exact_positive=exact_positive,exact_dead=exact_dead,exact_half_product_limit=512,exact_call_limit=8192)
            if coupled:audit.update(coupled_catalogue_calls=coupled_catalogue_calls,coupled_checks=coupled_checks,coupled_skips=coupled_skips,coupled_negative=coupled_negative,coupled_positive=coupled_positive,coupled_dead=coupled_dead,coupled_catalogue_product_limit=256,coupled_pair_product_limit=4096,coupled_pair_limit=2048,coupled_catalogue_call_limit=4096)
            if wide_coupled:audit.update(wide_coupled=True,mitm_half_product_limit=1024,mitm_output_limit=256,mitm_complete_catalogues=sum(v is not None for v in coupled_cache.values()),bitset_pair_join=True,coupled_catalogue_product_limit=None,coupled_pair_product_limit=None)
            return records,audit
        def conditional_propagation_controls():
            # Independently enumerate actual small degree covers satisfying
            # exact row membership, reversal and arbitrary certified conflicts.
            # Compare every reported deduction with every feasible cover.
            rr=random.Random(31620825);cases=0;covers=0;neg=pos=dead_count=0;clneg=clpos=cldead=0;rowtests=rowneg=rowpos=rowdead=0;newtests=newneg=newpos=newdead=0;windowtests=windowcovers=0
            for n in range(2,6):
                aa=list(itertools.product(range(n),repeat=2))
                # Avoid diagonal self-loops in this physical graph control.
                aa=[(a,b) for a,b in aa if a!=b]
                for trial in range(60):
                    pp={S:[] for S in range(4)}
                    for i in range(len(aa)):pp[rr.randrange(4)].append(i)
                    cc={}
                    for S,ix in pp.items():
                        if S==3 and trial%2==0:cc[S]=None;continue
                        cc[S]=[()]
                        for k in range(1,len(ix)+1):
                            for row in itertools.combinations(ix,k):
                                if len({aa[i][0] for i in row})==len({aa[i][1] for i in row})==k and rr.randrange(3)==0:cc[S].append(row)
                    old={(i,j) for i,j in itertools.combinations(range(len(aa)),2) if rr.randrange(30)==0}
                    bad={i for i in range(len(aa)) if rr.randrange(40)==0}
                    ng,ps,dd,audit=conditional_propagation(cc,aa,pp,list(range(n)),list(range(n)),old,bad)
                    # Second pass must preserve all covers, even with absent/unary consequents.
                    cg,cs,cd,_=conditional_propagation(cc,aa,pp,list(range(n)),list(range(n)),old|set(ng),bad|set(dd),round_limit=8,known_positive=ps)
                    assert not set(cg)&(old|set(ng)) and not set(cs)&set(ps)
                    clneg+=len(cg);clpos+=len(cs);cldead+=len(cd)
                    wr,wa=whole_row_propagation(cc,aa,pp,list(range(n)),list(range(n)),old|set(ng)|set(cg),bad|set(dd)|set(cd),ps+cs,{})
                    rowtests+=wa["tested_rows"];rowneg+=wa["negative"];rowpos+=wa["positive"];rowdead+=wa["dead"]
                    oldrows={(r["S"],tuple(r["row"])):r for r in wr}
                    strengthened,sa=whole_row_propagation(cc,aa,pp,list(range(n)),list(range(n)),old|set(ng)|set(cg),bad|set(dd)|set(cd),ps+cs,{},stronger=True,previous=oldrows)
                    newtests+=sa["tested_rows"];newneg+=sa["negative"];newpos+=sa["positive"];newdead+=sa["dead"]
                    ordered=sorted(((-len(row),len(rows),S,tuple(row)) for S,rows in cc.items() if rows is not None for row in rows))
                    offset=min(3,len(ordered))
                    window,wa2=whole_row_propagation(cc,aa,pp,list(range(n)),list(range(n)),old|set(ng)|set(cg),bad|set(dd)|set(cd),ps+cs,{},row_limit=3,stronger=True,row_offset=offset,diverse=True)
                    assert wa2["tested_rows"]==min(3,len(ordered)-offset)
                    assert not {(r["S"],tuple(r["row"])) for r in window}&{(q[2],q[3]) for q in ordered[:offset]}
                    windowtests+=wa2["tested_rows"]
                    for perm in itertools.permutations(range(n)):
                        if any((a,b) not in aa for a,b in enumerate(perm)):continue
                        selected={aa.index((a,b)) for a,b in enumerate(perm)}
                        if selected&bad or any({i,j}<=selected for i,j in old):continue
                        if any(perm[perm[a]]==a for a in range(n)):continue
                        if any(rows is not None and tuple(sorted(selected.intersection(pp[S]))) not in rows for S,rows in cc.items()):continue
                        assert not selected.intersection(dd)
                        assert all(not({i,j}<=selected) for i,j in ng)
                        assert all(i not in selected or j in selected for i,j in ps)
                        assert not selected.intersection(cd)
                        assert all(not({i,j}<=selected) for i,j in cg)
                        assert all(i not in selected or j in selected for i,j in cs)
                        for r in wr+strengthened+window:
                            if tuple(sorted(selected.intersection(pp[r["S"]])))!=tuple(r["row"]):continue
                            assert not r["dead"] and not selected.intersection(r["negative"]) and set(r["positive"])<=selected
                        covers+=1;windowcovers+=1
                    cases+=1;neg+=len(ng);pos+=len(ps);dead_count+=len(dd)
            # Explicit forced three-cycle and a contradictory slot fixture.
            aa=[(0,1),(1,2),(2,0),(0,2),(1,0),(2,1)]
            cc={0:None};pp={0:list(range(6))}
            ng,ps,dd,_=conditional_propagation(cc,aa,pp,[0,1,2],[0,1,2],[],[])
            assert not dd and (0,1) in ps and (0,2) in ps
            ng2,ps2,dd2,_=conditional_propagation(cc,aa,pp,[0,1,2],[0,1,2],[],[1])
            assert 0 in dd2
            assert covers>0 and pos>0 and dead_count>0
            # On a full fallback digraph choose a known valid cover and supply
            # valid implication constraints. The synthetic feasible set is all
            # degree covers respecting them; test both forward and contrapositive.
            aa=[(a,b) for a,b in itertools.product(range(5),repeat=2) if a!=b]
            pp={0:list(range(len(aa)))};cc={0:None}
            ix={e:i for i,e in enumerate(aa)}
            # 0->1 entails 2->3, which entails 3->4.
            u,v,w=map(ix.__getitem__,[(0,1),(2,3),(3,4)])
            known=[(u,v),(v,w)]
            cg,cs,cd,_=conditional_propagation(cc,aa,pp,list(range(5)),list(range(5)),[],[],round_limit=8,known_positive=known)
            assert (u,w) in cs and u not in cd
            # Forbid the last consequent: both antecedents become impossible.
            # When a unary arc is already forbidden it is outside the universe.
            _,_,dead2,_=conditional_propagation(cc,aa,pp,list(range(5)),list(range(5)),[],[w],round_limit=8,known_positive=known)
            assert u in dead2 and v in dead2
            fixture_covers=0
            for perm in itertools.permutations(range(5)):
                if any((a,b) not in ix for a,b in enumerate(perm)):continue
                if any(perm[perm[a]]==a for a in range(5)):continue
                selected={ix[a,b] for a,b in enumerate(perm)}
                if any(i in selected and j not in selected for i,j in known):continue
                assert not selected.intersection(cd)
                assert all(not({i,j}<=selected) for i,j in cg)
                assert all(i not in selected or j in selected for i,j in cs)
                fixture_covers+=1
            assert fixture_covers>0 and rowtests>0 and rowdead>0 and rowneg+rowpos>0 and windowtests>0 and windowcovers==covers
            return dict(diverse_window_tests=windowtests,diverse_window_feasible_covers=windowcovers,row_matching_tests=newtests,row_matching_negative=newneg,row_matching_positive=newpos,row_matching_dead=newdead,whole_row_tests=rowtests,whole_row_negative=rowneg,whole_row_positive=rowpos,whole_row_dead=rowdead,cases=cases,feasible_covers=covers,negative_cuts=neg,positive_implications=pos,unary=dead_count,closure_negative=clneg,closure_positive=clpos,closure_unary=cldead,implication_fixture_covers=fixture_covers,forward_chain_fixture=True,absent_consequent_fixture=True,forced_cycle_fixture=True,contradictory_slot_fixture=True)
        propagation_controls=conditional_propagation_controls()
        (out/"conditional-propagation-controls.json").write_text(json.dumps(propagation_controls,indent=2)+"\n")
        # Exact CRT-factorized pole relation. For a pole with spans d and L=lcm(|d|),
        # weights w=L/d are signed integers. Every assignment has |sum(w*x)|<=B=sum(|w|).
        # The pairwise coprime prime-power factors of L, plus q coprime to L
        # with q*L>B, give an exact equivalence to all modular zero tests.
        # Use small complete Boolean residue catalogues, quotient equations for large supports.
        # Hall row unions and cardinalities are necessary projections only, not truncated row channels.
        def crt_spec(spans):
            L=math.lcm(*(abs(d) for d in spans));weights=[L//d for d in spans]
            B=sum(map(abs,weights));q=max(2,B//L+1)
            while math.gcd(q,L)!=1:q+=1
            mods=prime_powers({abs(d) for d in spans})+[q]
            assert math.prod(mods)==L*q>B and all(math.gcd(a,b)==1 for a,b in itertools.combinations(mods,2))
            return L,weights,B,mods
        def add_crt_pole(model,variables,spans,tag):
            L,weights,B,mods=crt_spec(spans);records=[]
            for m in mods:
                residues=[(v+m//2)%m-m//2 for v in weights]
                active=[(i,r) for i,r in enumerate(residues) if r]
                if not active:
                    records.append(dict(modulus=m,mode="zero",support=[]));continue
                ids=[i for i,r in active];rr=[r for i,r in active]
                assert all((weights[i]-r)%m==0 for i,r in active)
                if len(active)<=9:
                    rows=[bits for bits in itertools.product((0,1),repeat=len(active)) if sum(b*r for b,r in zip(bits,rr))%m==0]
                    assert rows and (0,)*len(active) in rows
                    model.add_allowed_assignments([variables[i] for i in ids],rows)
                    records.append(dict(modulus=m,mode="complete_table",support=active,rows=len(rows)))
                elif m<=9:
                    # The layered automaton represents the exact modular sum.
                    # Restrict each layer to residues reachable from zero and
                    # able to reach zero using the remaining coefficients.
                    pref=[{0}]
                    for r in rr:pref.append(pref[-1]|{(v+r)%m for v in pref[-1]})
                    suf=[set() for _ in range(len(rr)+1)];suf[-1]={0}
                    for k in range(len(rr)-1,-1,-1):
                        suf[k]=suf[k+1]|{(v+rr[k])%m for v in suf[k+1]}
                    viable=[{v for v in pref[k] if (-v)%m in suf[k]} for k in range(len(rr)+1)]
                    assert viable[0]==viable[-1]=={0}
                    transitions=[]
                    for k,r in enumerate(rr):
                        for v in sorted(viable[k]):
                            for b in (0,1):
                                u=(v+b*r)%m
                                if u in viable[k+1]:transitions.append((k*m+v,b,(k+1)*m+u))
                    assert transitions
                    model.add_automaton([variables[i] for i in ids],0,[len(rr)*m],transitions)
                    records.append(dict(modulus=m,mode="automaton",support=active,state_counts=list(map(len,viable)),transitions=len(transitions)))
                else:
                    lo=sum(min(0,r) for r in rr);hi=sum(max(0,r) for r in rr)
                    z=model.new_int_var(-((-lo)//m),hi//m,f"quotient_{tag}_{m}")
                    model.add(sum(variables[i]*r for i,r in active)==m*z)
                    records.append(dict(modulus=m,mode="quotient",support=active,lower=-((-lo)//m),upper=hi//m))
            return dict(lcm=str(L),weights=list(map(str,weights)),bound=str(B),moduli=records)
        # Independent exact Fraction truth tables, then actual CP-SAT enumeration of model assignments.
        class CRTCollector(cp.CpSolverSolutionCallback):
            def __init__(self,vs):super().__init__();self.vs=vs;self.rows=set()
            def on_solution_callback(self):self.rows.add(tuple(self.value(v) for v in self.vs))
        crt_controls=[];rng_crt=random.Random(31620896)
        fixtures=[[1,-2,-3,-6],[2,-3,-6,7,-14,21],list(range(1,12)),[4,12,20,28,36,44,-52,-60,-68,-76,-84],[2,-2]*6]
        fixtures.extend([[rng_crt.choice((-1,1))*rng_crt.randint(1,45) for _ in range(7)] for j in range(12)])
        for j,spans in enumerate(fixtures):
            m=cp.CpModel();vv=[m.new_bool_var(f"b{i}") for i in range(len(spans))]
            spec=add_crt_pole(m,vv,spans,f"control{j}")
            want={bits for bits in itertools.product((0,1),repeat=len(spans)) if sum(fractions.Fraction(b,d) for b,d in zip(bits,spans))==0}
            solver=cp.CpSolver();solver.parameters.enumerate_all_solutions=True;solver.parameters.num_search_workers=1
            collect=CRTCollector(vv);assert solver.solve(m,collect)==cp.OPTIMAL
            assert collect.rows==want
            crt_controls.append(dict(spans=spans,assignments=2**len(spans),neutral=len(want),spec=spec))
            renew_if_due()
        assert any(t["mode"]=="automaton" for q in crt_controls for t in q["spec"]["moduli"])
        (out/"crt-controls.json").write_text(json.dumps(crt_controls,indent=2)+"\n")
        # Necessary GF(2) equations from exact primitive pole and degree
        # equations and the affine hulls of complete Hall catalogues.
        def bitids(mask):
            while mask:
                l=mask&-mask;yield l.bit_length()-1;mask^=l
        def affine_equations(ix,rows):
            if not rows:return [(0,1)]
            pos={v:k for k,v in enumerate(ix)}
            masks=[sum(1<<pos[i] for i in row) for row in rows]
            assert all(len(row)==len(set(row)) for row in rows)
            origin=masks[0];basis={}
            for x in masks:
                x^=origin
                while x:
                    p=x.bit_length()-1
                    if p not in basis:basis[p]=x;break
                    x^=basis[p]
            piv=sorted(basis);result=[]
            for j in range(len(ix)):
                if j in basis:continue
                v=1<<j
                for p in piv:
                    if (v&basis[p]).bit_count()%2:v^=1<<p
                rhs=(v&origin).bit_count()%2
                assert all((v&x).bit_count()%2==rhs for x in masks)
                result.append((sum(1<<ix[k] for k in bitids(v)),rhs))
            assert len(result)+len(basis)==len(ix)
            return result
        def eliminate_parity(rows):
            basis={};contradiction=None
            for j,(mask,rhs) in enumerate(rows):
                provenance=1<<j
                while mask:
                    p=mask.bit_length()-1
                    if p not in basis:basis[p]=(mask,rhs,provenance);break
                    a,b,c=basis[p];mask^=a;rhs^=b;provenance^=c
                if not mask and rhs:contradiction=(mask,rhs,provenance);break
            for p in sorted(basis):
                a,b,c=basis[p]
                for q in sorted(basis):
                    if q<=p:continue
                    x,y,z=basis[q]
                    if x&(1<<p):basis[q]=(x^a,y^b,z^c)
            return list(basis.values()),contradiction
        def add_xor(m,vs,ids,rhs):
            if not ids:
                if rhs:m.add_bool_or([])
                return
            lits=[vs[i] for i in ids]
            if not rhs:lits[0]=lits[0].Not()
            m.add_bool_xor(lits)
        def verify_parity_combination(source,mask,rhs,provenance):
            support=set();b=0
            for j in bitids(provenance):
                support.symmetric_difference_update(source[j]["indices"])
                b^=source[j]["rhs"]
            assert support==set(bitids(mask)) and b==rhs
        def parity_projection(m,vs,arcs,tails,heads,poles,catalogues):
            source=[];eq=[]
            def add(mask,rhs,kind,label):
                if mask or rhs:
                    source.append(dict(kind=kind,label=label,indices=list(bitids(mask)),rhs=rhs))
                    eq.append((mask,rhs))
            outids=collections.defaultdict(list);inids=collections.defaultdict(list)
            for i,(a,b) in enumerate(arcs):outids[a].append(i);inids[b].append(i)
            for a in tails:add(sum(1<<i for i in outids[a]),1,"out_degree",a)
            for b in heads:add(sum(1<<i for i in inids[b]),1,"in_degree",b)
            for row in poles:
                ix=row["indices"];S=row["pole"]
                add(sum(1<<i for i,w in zip(ix,row["weights"]) if int(w)%2),0,"primitive_pole",S)
            base_equations=set(eq)
            for row in poles:
                ix=row["indices"];S=row["pole"];local=catalogues[S]
                if local is not None:
                    for mask,rhs in affine_equations(ix,local):add(mask,rhs,"hall_affine",S)
                renew_if_due()
            basis,contradiction=eliminate_parity(eq)
            for mask,rhs,why in basis+([contradiction] if contradiction is not None else []):
                verify_parity_combination(source,mask,rhs,why)
            candidates=[(mask,rhs,1<<j) for j,(mask,rhs) in enumerate(eq) if source[j]["kind"]=="hall_affine" and (mask.bit_count()>=2 or not mask)]
            candidates+=basis
            if contradiction is not None:candidates.append(contradiction)
            cuts=[];seen=set(base_equations)
            for mask,rhs,why in sorted(candidates,key=lambda r:(r[0].bit_count(),-r[2].bit_count(),r[0],r[1])):
                if (mask,rhs) in seen or mask.bit_count()>48:continue
                if mask.bit_count()==1 and why.bit_count()==1:continue
                if len(cuts)>=600:break
                verify_parity_combination(source,mask,rhs,why)
                ids=list(bitids(mask));add_xor(m,vs,ids,rhs)
                cuts.append(dict(indices=ids,rhs=rhs,source_indices=list(bitids(why))))
                seen.add((mask,rhs))
            assert cuts, "No genuinely new parity constraint; do not repeat the preceding model"
            return dict(source_rows=source,rank=len(basis),basis_rows=[dict(indices=list(bitids(a)),rhs=b,source_indices=list(bitids(c))) for a,b,c in basis],cuts=cuts,contradiction=None if contradiction is None else dict(indices=[],rhs=1,source_indices=list(bitids(contradiction[2]))))
        # Exhaustive Boolean controls against explicit affine closure and original
        # assignment enumeration, including actual XOR semantics on 24 fixtures.
        grng=random.Random(31620897);gf_controls=[]
        for test in range(400):
            nn=grng.randint(1,8);universe=list(range(1<<nn))
            subset=grng.sample(universe,grng.randrange(len(universe)+1))
            equations=affine_equations(list(range(nn)),[list(bitids(v)) for v in subset])
            if subset:
                span={0}
                for v in subset:span|={u^(v^subset[0]) for u in span}
                expected={u^subset[0] for u in span}
            else:expected=set()
            assert {u for u in universe if all((u&a).bit_count()%2==b for a,b in equations)}==expected
            original=[(grng.randrange(1<<nn),grng.randrange(2)) for j in range(grng.randint(1,15))]+equations
            original_source=[dict(indices=list(bitids(a)),rhs=b) for a,b in original]
            basis,contradiction=eliminate_parity(original)
            for a,b,c in basis+([contradiction] if contradiction is not None else []):verify_parity_combination(original_source,a,b,c)
            want={u for u in universe if all((u&a).bit_count()%2==b for a,b in original)}
            got=set() if contradiction is not None else {u for u in universe if all((u&a).bit_count()%2==b for a,b,_ in basis)}
            assert got==want
            if test<24:
                m=cp.CpModel();vv=[m.new_bool_var(f"gf{i}") for i in range(nn)]
                for a,b,_ in basis+([contradiction] if contradiction is not None else []):add_xor(m,vv,list(bitids(a)),b)
                solver=cp.CpSolver();solver.parameters.enumerate_all_solutions=True;solver.parameters.num_search_workers=1
                collect=CRTCollector(vv);status=solver.solve(m,collect)
                assert status in (cp.OPTIMAL,cp.INFEASIBLE)
                assert {sum(x<<i for i,x in enumerate(bits)) for bits in collect.rows}==want
            gf_controls.append(dict(test=test,variables=nn,catalogue_size=len(subset),affine_rows=len(equations),rank=len(basis),contradiction=contradiction is not None,solutions=len(want),cp_sat_checked=test<24))
            if test%25==0:renew_if_due()
        (out/"gf2-controls.json").write_text(json.dumps(gf_controls,indent=2)+"\n")
        # Exact variable quotient from the complete RREF, with independent
        # symbolic replay of all original source equations.
        def quotient_map(n,projection):
            assert projection["contradiction"] is None
            piv={max(row["indices"]) for row in projection["basis_rows"]}
            assert len(piv)==projection["rank"]
            ex=[(1<<i,0) for i in range(n)]
            for row in projection["basis_rows"]:
                p=max(row["indices"]);rest=set(row["indices"])-{p}
                assert not rest&piv
                ex[p]=(sum(1<<i for i in rest),row["rhs"])
            keys=sorted({mask for mask,b in ex if mask})
            by={mask:j for j,mask in enumerate(keys)}
            mp=[(by[mask] if mask else -1,b) for mask,b in ex]
            free=[i for i in range(n) if i not in piv]
            assert all(1<<i in by for i in free)
            for row in projection["source_rows"]:
                mask=0;b=0
                for i in row["indices"]:mask^=ex[i][0];b^=ex[i][1]
                assert mask==0 and b==row["rhs"]
            return mp,keys,by,free
        def build_quotient(model,n,projection):
            mp,keys,by,free=quotient_map(n,projection)
            vv=[model.new_bool_var(f"q{j}") for j in range(len(keys))]
            for j,mask in enumerate(keys):
                if mask.bit_count()>1:add_xor(model,vv,[j]+[by[1<<i] for i in bitids(mask)],0)
            zero=model.new_constant(0);one=model.new_constant(1)
            rv=[(one if b else zero) if j<0 else (vv[j].Not() if b else vv[j]) for j,b in mp]
            return rv,vv,mp,keys,free
        def add_quotient_pole(model,vv,mp,indices,weights,mods,tag):
            # W = offset + sum_j coeff_j*q_j exactly. Product of the
            # original coprime moduli exceeds sum(abs(original weights)).
            offset=0;coeff=collections.defaultdict(int)
            for i,w in zip(indices,weights):
                j,b=mp[i];offset+=w*b
                if j>=0:coeff[j]+=(-w if b else w)
            audit=[]
            for m in mods:
                target=(-offset)%m
                active=[(j,(v+m//2)%m-m//2) for j,v in sorted(coeff.items()) if v%m]
                ids=[j for j,v in active];rr=[v for j,v in active]
                rec=dict(modulus=m,target=target,support=active)
                if not active:
                    if target:model.add_bool_or([])
                    rec["mode"]="constant"
                elif len(active)<=9:
                    rows=[bits for bits in itertools.product((0,1),repeat=len(active)) if sum(b*r for b,r in zip(bits,rr))%m==target]
                    if rows:model.add_allowed_assignments([vv[j] for j in ids],rows)
                    else:model.add_bool_or([])
                    rec.update(mode="complete_table",rows=len(rows))
                elif m<=9:
                    pref=[{0}]
                    for r in rr:pref.append(pref[-1]|{(v+r)%m for v in pref[-1]})
                    suf=[set() for _ in range(len(rr)+1)];suf[-1]={0}
                    for k in range(len(rr)-1,-1,-1):suf[k]=suf[k+1]|{(v+rr[k])%m for v in suf[k+1]}
                    viable=[{v for v in pref[k] if (target-v)%m in suf[k]} for k in range(len(rr)+1)]
                    if not viable[0]:
                        model.add_bool_or([]);rec.update(mode="empty_automaton")
                    else:
                        assert viable[0]=={0} and viable[-1]=={target}
                        transitions=[]
                        for k,r in enumerate(rr):
                            for v in sorted(viable[k]):
                                for b in (0,1):
                                    u=(v+b*r)%m
                                    if u in viable[k+1]:transitions.append((k*m+v,b,(k+1)*m+u))
                        model.add_automaton([vv[j] for j in ids],0,[len(rr)*m+target],transitions)
                        rec.update(mode="automaton",state_counts=list(map(len,viable)),transitions=len(transitions))
                else:
                    lo=sum(min(0,r) for r in rr);hi=sum(max(0,r) for r in rr)
                    lower=-((target-lo)//m);upper=(hi-target)//m
                    if lower>upper:model.add_bool_or([])
                    else:
                        z=model.new_int_var(lower,upper,f"quotient_q{tag}_{m}")
                        model.add(sum(vv[j]*r for j,r in active)==target+m*z)
                    rec.update(mode="quotient",lower=lower,upper=upper)
                audit.append(rec)
            return dict(pole=tag,offset=str(offset),coefficients=[[j,str(v)] for j,v in sorted(coeff.items()) if v],moduli=audit)
        qrng=random.Random(31620898);quotient_controls=[]
        for trial in range(48):
            nn=qrng.randrange(2,9) if trial<44 else 12
            seed=qrng.randrange(1<<nn)
            masks=[qrng.randrange(1<<nn) for _ in range(qrng.randrange(nn+1))]
            eq=[(mask,(mask&seed).bit_count()%2) for mask in masks]
            basis,contr=eliminate_parity(eq);assert contr is None
            proj=dict(source_rows=[dict(indices=list(bitids(mask)),rhs=b) for mask,b in eq],rank=len(basis),basis_rows=[dict(indices=list(bitids(mask)),rhs=b) for mask,b,why in basis],contradiction=None)
            m=cp.CpModel();vv0,vv1,mp,keys,free=build_quotient(m,nn,proj)
            spans=[qrng.choice((-1,1))*qrng.randint(1,36) for i in range(nn)]
            L,weights,B,mods=crt_spec(spans)
            add_quotient_pole(m,vv1,mp,list(range(nn)),weights,mods,trial)
            want={tuple((mask>>i)&1 for i in range(nn)) for mask in range(1<<nn) if all((a&mask).bit_count()%2==b for a,b in eq) and sum(fractions.Fraction((mask>>i)&1,d) for i,d in enumerate(spans))==0}
            solver=cp.CpSolver();solver.parameters.enumerate_all_solutions=True;solver.parameters.num_search_workers=1
            assert not m.validate(),m.validate()
            collect=CRTCollector(vv0);status=solver.solve(m,collect)
            assert status in (cp.OPTIMAL,cp.INFEASIBLE) and collect.rows==want
            quotient_controls.append(dict(test=trial,n=nn,rank=len(basis),classes=len(keys),accepted=len(want)))
            if trial%8==0:renew_if_due()
        (out/"affine-quotient-controls.json").write_text(json.dumps(quotient_controls,indent=2)+"\n")
        portfolio=[dict(C=126,shift=14,sink=24,core_id=3)]
        assert portfolio==[{k:last96[-1][k] for k in ("C","shift","sink","core_id")}]
        screened=[];screen_by_geom={};screen_hints={}
        independent_geometry={126:(107,112,11346)}
        for g in portfolio:
            renew_if_due()
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            assert head(BRANCH)==BASE
            w,sh,si,co=(g[k] for k in ("C","shift","sink","core_id"))
            entry=dict(**g,solver="Exact CRT degree cover after full affine quotient and coefficient aggregation",formal_exclusion=False,exact_upper_verified=False,cap_full_replay=False,full_problem_solved=False,source_sha256=sha(pathlib.Path(__file__).read_bytes()),eligible_neutral_degree_cover=False)
            screen_dest=out/f"screen-C{w}-core{co}"
            try:
                comp0,nc0,starts0,ends0,outs0,ins0=native.phys.free_chains(w,sh,si,co)
                n0=len(outs0);assert n0==len(ins0)==w-19 and nc0==n0+5
                rt0=sorted(outs0);rh0=sorted(ins0)
                raw0=[(a,b) for a in rt0 for b in rh0 if a!=b and comp0[a]!=comp0[b]]
                a0,p0=prune(raw0);a0,m0=modular_prune(a0)
                assert len(a0)==len(set(a0)) and set(a0)<=set(raw0)
                assert (n0,nc0,len(raw0))==independent_geometry[w], "Independent geometry reconstruction changed"
                trace=screen_dest.with_suffix(".json")
                trace.write_text(json.dumps(dict(geometry=g,initial_arcs=len(raw0),retained_arcs=a0,eliminations=p0,modular_eliminations=m0),separators=(",",":"))+"\n")
                ah=sha(json.dumps(a0,separators=(",",":")).encode())
                assert len(a0)<=len(raw0)
                assert ah==last96[-1]["retained_sha256"] and len(a0)==last96[-1]["retained_arcs"], "Frozen C126 retained support changed"
                entry.update(slots=n0,components=nc0,initial_arcs=len(raw0),retained_arcs=len(a0),retained_sha256=ah,pruning_trace_sha256=sha(trace.read_bytes()))
                poles0=collections.defaultdict(list)
                for i,(a,b) in enumerate(a0):poles0[a+b].append(i)
                cats0,rejected0,audit0=hall_catalogues(a0,poles0,rt0,rh0,comp0)
                hall0=screen_dest.with_suffix(".hall.json")
                hall0.write_text(json.dumps(dict(audit=audit0,cycle_rejected=rejected0,catalogues=cats0),separators=(",",":"))+"\n")
                rm=cp.CpModel();rv=[rm.new_bool_var(f"e{i}") for i in range(len(a0))]
                os0=collections.defaultdict(list);is0=collections.defaultdict(list)
                for i,(a,b) in enumerate(a0):os0[a].append(rv[i]);is0[b].append(rv[i])
                for a in rt0:rm.add_exactly_one(os0[a])
                for b in rh0:rm.add_exactly_one(is0[b])
                # Reverse physical arcs cannot both occur in a valid cap.
                lookup0={e:i for i,e in enumerate(a0)}
                for i,(a,b) in enumerate(a0):
                    if a<b and (b,a) in lookup0:rm.add(rv[i]+rv[lookup0[b,a]]<=1)
                pole_records=[];channels0=0;fallback0=0
                for S,ix in sorted(poles0.items()):
                    spans=[a0[i][1]-a0[i][0] for i in ix]
                    spec=add_crt_pole(rm,[rv[i] for i in ix],spans,S)
                    rows=cats0[S]
                    if rows is not None:
                        # Every physical cap's local row is in this complete Hall-filtered catalogue.
                        # Its union and possible cardinalities are sound necessary projections.
                        support={i for row in rows for i in row}
                        for i in ix:
                            if i not in support:rm.add(rv[i]==0)
                        if not rows:rm.add_bool_or([])
                        else:
                            sizes=sorted({len(row) for row in rows})
                            count=rm.new_int_var(0,len(ix),f"cardinality_{S}")
                            rm.add(count==sum(rv[i] for i in ix))
                            rm.add_allowed_assignments([count],[(k,) for k in sizes])
                        channels0+=1
                    else:fallback0+=1
                    pole_records.append(dict(pole=S,indices=ix,**spec,hall_projection=rows is not None))
                    renew_if_due()
                crtfile=screen_dest.with_suffix(".crt-catalogues.json")
                crtfile.write_text(json.dumps(pole_records,separators=(",",":"))+"\n")
                entry.update(crt_catalogue_sha256=sha(crtfile.read_bytes()),residue_tables=sum(t["mode"]=="complete_table" for p in pole_records for t in p["moduli"]),residue_automata=sum(t["mode"]=="automaton" for p in pole_records for t in p["moduli"]),automaton_states=sum(sum(t.get("state_counts",[])) for p in pole_records for t in p["moduli"]),automaton_transitions=sum(t.get("transitions",0) for p in pole_records for t in p["moduli"]),quotient_rows=sum(t["mode"]=="quotient" for p in pole_records for t in p["moduli"]))
                projection=parity_projection(rm,rv,a0,rt0,rh0,pole_records,cats0)
                gfile=screen_dest.with_suffix(".gf2-projection.json")
                gfile.write_text(json.dumps(projection,separators=(",",":"))+"\n")
                entry.update(gf2_projection_sha256=sha(gfile.read_bytes()),gf2_source_rows=len(projection["source_rows"]),gf2_rank=projection["rank"],gf2_cuts=len(projection["cuts"]),gf2_cross_row_cuts=sum(len(r["source_indices"])>1 for r in projection["cuts"]),gf2_contradiction=projection["contradiction"] is not None)
                # Reproduce the original exact source system before reducing.
                # Its model is not solved again.
                assert entry["gf2_projection_sha256"]==prev97["gf2_projection_sha256"]
                assert entry["crt_catalogue_sha256"]==prev97["crt_catalogue_sha256"]
                assert sha(hall0.read_bytes())==prev97["hall_sha256"]
                rm=cp.CpModel()
                rv,vv,mp,keys,free=build_quotient(rm,len(a0),projection)
                assert (len(a0),len(keys),len(free),sum(j<0 and b==0 for j,b in mp),sum(j<0 and b==1 for j,b in mp))==(5267,4752,4216,151,0)
                os0=collections.defaultdict(list);is0=collections.defaultdict(list)
                for i,(a,b) in enumerate(a0):os0[a].append(rv[i]);is0[b].append(rv[i])
                for a in rt0:rm.add(sum(os0[a])==1)
                for b in rh0:rm.add(sum(is0[b])==1)
                for i,(a,b) in enumerate(a0):
                    if a<b and (b,a) in lookup0:rm.add(rv[i]+rv[lookup0[b,a]]<=1)
                reduced=[]
                for row in pole_records:
                    S=row["pole"];ix=row["indices"];weights=list(map(int,row["weights"]))
                    mods=[t["modulus"] for t in row["moduli"]]
                    assert math.prod(mods)>sum(map(abs,weights))
                    reduced.append(add_quotient_pole(rm,vv,mp,ix,weights,mods,S))
                    rows=cats0[S]
                    if rows is not None:
                        support={i for row0 in rows for i in row0}
                        for i in ix:
                            if i not in support:rm.add(rv[i]==0)
                        if not rows:rm.add_bool_or([])
                        else:
                            sizes=sorted({len(row0) for row0 in rows})
                            count=rm.new_int_var(0,len(ix),f"qcardinality_{S}")
                            rm.add(count==sum(rv[i] for i in ix))
                            rm.add_allowed_assignments([count],[(k,) for k in sizes])
                    renew_if_due()
                old_occ=sum(len(t["support"]) for p in pole_records for t in p["moduli"])
                new_occ=sum(len(t["support"]) for p in reduced for t in p["moduli"])
                modes=collections.Counter(t["mode"] for p in reduced for t in p["moduli"])
                assert (old_occ,new_occ)==(14677,13521)
                assert modes=={"constant":166,"complete_table":369,"automaton":314,"quotient":151},modes
                quotient_file=screen_dest.with_suffix(".affine-quotient.json")
                quotient_file.write_text(json.dumps(dict(source_projection_sha256=entry["gf2_projection_sha256"],class_map=mp,free_indices=free,class_free_support=[list(bitids(k)) for k in keys],reduced_poles=reduced,old_modular_occurrences=old_occ,new_modular_occurrences=new_occ,modular_modes=dict(modes)),separators=(",",":"))+"\n")
                entry.update(affine_quotient_sha256=sha(quotient_file.read_bytes()),affine_classes=len(keys),affine_free_variables=len(free),remaining_parity_relations=len(keys)-len(free),affine_zero_arcs=sum(j<0 and b==0 for j,b in mp),original_modular_occurrences=old_occ,quotient_modular_occurrences=new_occ,quotient_modes=dict(modes),quotient_controls=len(quotient_controls))
                assert not rm.validate(),rm.validate()
                pb0=screen_dest.with_suffix(".relax.pb")
                assert rm.export_to_file(str(pb0))
                entry.update(model_sha256=sha(pb0.read_bytes()),hall_sha256=sha(hall0.read_bytes()),channel_poles=channels0,fallback_poles=fallback0,model_variables=len(rm.proto.variables),model_constraints=len(rm.proto.constraints))
                assert entry["model_sha256"] not in prior_model_hashes
                renew_if_due()
                rs=cp.CpSolver()
                rs.parameters.max_time_in_seconds=180
                rs.parameters.num_search_workers=4
                rs.parameters.random_seed=316208+w*10+co
                status0=rs.solve(rm)
                assert status0!=cp.MODEL_INVALID,rs.solution_info()
                entry.update(status=rs.status_name(status0),solver_seconds=rs.wall_time,branches=rs.num_branches,conflicts=rs.num_conflicts,solver_response=rs.response_stats())
                if status0 in (cp.OPTIMAL,cp.FEASIBLE):
                    ids=[i for i,v in enumerate(rv) if rs.value(v)]
                    edges=[a0[i] for i in ids]
                    assert collections.Counter(a for a,b in edges)==collections.Counter(rt0)
                    assert collections.Counter(b for a,b in edges)==collections.Counter(rh0)
                    charge=collections.defaultdict(fractions.Fraction)
                    for a,b in edges:charge[a+b]+=fractions.Fraction(1,b-a)
                    assert all(v==0 for v in charge.values())
                    isforest=forest_ok([(comp0[a],comp0[b]) for a,b in edges])
                    cand=screen_dest.with_suffix(".degree-cover.json")
                    cand.write_text(json.dumps(dict(geometry=g,selected=edges,acyclic=isforest),indent=2)+"\n")
                    entry.update(eligible_neutral_degree_cover=True,neutral_degree_cover_verified=True,acyclic_relaxed_cover=isforest,degree_cover_sha256=sha(cand.read_bytes()))
                    screen_hints[(w,sh,si,co)]=set(edges)
            except Exception as exc:
                entry.update(status="SCREEN_ERROR",error=type(exc).__name__+": "+str(exc),eligible_neutral_degree_cover=False)
                screen_dest.with_suffix(".exception.txt").write_text(traceback.format_exc())
            screen_dest.with_suffix(".relax.receipt.json").write_text(json.dumps(entry,indent=2)+"\n")
            screened.append(entry)
            screen_by_geom[(w,sh,si,co)]=entry
            if entry.get("acyclic_relaxed_cover"):break
        eligible=[q for q in screened if q["eligible_neutral_degree_cover"]]
        eligible.sort(key=lambda q:(not q["acyclic_relaxed_cover"],fractions.Fraction(q["retained_arcs"],q["slots"]),q["C"]))
        chosen=[{k:eligible[0][k] for k in ("C","shift","sink","core_id")}] if eligible else []
        screen_file=out/"geometry-screen.json"
        screen_file.write_text(json.dumps(dict(screened=screened,chosen=chosen,criterion="frozen C126 support; exact full affine quotient before CRT coefficient aggregation and physical degree constraints; verify any lifted cover before full physical circuit"),indent=2)+"\n")
        print("GEOMETRY_SCREEN="+json.dumps(dict(screened=screened,chosen=chosen)),flush=True)
        (out/"domains.json").write_text(json.dumps(dict(chosen=chosen,unfixed=True,geometry_screen_sha256=sha(screen_file.read_bytes()),new_constraints="Frozen C126 with full provenance-checked affine variable quotient; exact degrees, Hall projections, reverse-arc restrictions and CRT neutrality after coefficient aggregation; no formal exclusion."),indent=2)+"\n")
        results=[];begin=monotonic()
        for x in chosen:
            renew_if_due()
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            assert head(BRANCH)==BASE
            # Reserve ample wall-clock time for immutable checkpoint and release.
            if results and monotonic()-begin>420:break
            C,s,z,core=(x[k] for k in ("C","shift","sink","core_id"))
            mask=0;dest=out/f"unfixed-C{C}-core{core}"
            info=dict(**x,mask=mask,solver="Exact complete physical circuit at new geometries",base=base_digit,source_sha256=sha(pathlib.Path(__file__).read_bytes()),exact_upper_verified=False,cap_full_replay=False,full_problem_solved=False,formal_exclusion=False)
            t0=monotonic();stage="build"
            try:
                comp,nc,starts,ends,outs,ins=native.phys.free_chains(C,s,z,core)
                n=len(outs);assert len(ins)==n and nc==n+5
                screened_record=screen_by_geom[(C,s,z,core)]
                assert screened_record["eligible_neutral_degree_cover"] and (n,nc)==(screened_record["slots"],screened_record["components"]), "Screened geometry check mismatch"
                fixed=[]
                flat,contracted,roots=replay(fixed)
                rt=sorted(outs);rh=sorted(ins)
                raw_arcs=[(a,b) for a in rt for b in rh if a!=b and contracted[a]!=contracted[b]]
                assert len(raw_arcs)==screened_record["initial_arcs"], "Screened initial arc census mismatch"
                arcs,removed=prune(raw_arcs)
                arcs,modular_removed=modular_prune(arcs)
                assert sha(json.dumps(arcs,separators=(",",":")).encode())==screened_record["retained_sha256"] and len(arcs)==screened_record["retained_arcs"], "Screened support changed"
                info["geometry_screen_sha256"]=sha(screen_file.read_bytes())
                assert len(arcs)==len(set(arcs)) and set(arcs)<=set(raw_arcs)
                pruning=dest.with_suffix(".pruning.json")
                pruning.write_text(json.dumps(dict(initial_arcs=len(raw_arcs),retained_arcs=len(arcs),eliminations=removed,modular_eliminations=modular_removed),separators=(",",":"))+"\n")
                info.update(initial_arcs=len(raw_arcs),retained_arcs=len(arcs),eliminated_spans=len(removed),modular_eliminated_arcs=sum(len(r["removed"]) for r in modular_removed),pruning_sha256=sha(pruning.read_bytes()))
                hint=screen_hints[(C,s,z,core)]
                assert hint<=set(arcs)
                if screened_record["acyclic_relaxed_cover"]:
                    # Acyclic neutral degree cover is a candidate, not yet a checked physical cap.
                    by=collections.defaultdict(list)
                    for a,b in sorted(hint):by[a+b].append((a,b))
                    all_edges,_components,_roots=replay(fixed+sorted(by.items()))
                    assert len(all_edges)==n
                    assert collections.Counter(a for a,b in all_edges)==collections.Counter(outs)
                    assert collections.Counter(b for a,b in all_edges)==collections.Counter(ins)
                    info["exact_residual_forest_verified"]=True
                    info["status"]="EXACT_SCREEN_FOREST"
                    stage="physical_and_48_path_replay"
                    native.phys.save_incumbent(info,dest,all_edges)
                    if info["cap_full_replay"]:
                        q=subprocess.run([sys.executable,str(root/"cap-prefix-review/export_mixed_q.py"),str(dest.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],cwd=root,env=env,capture_output=True,text=True,timeout=50)
                        (out/"export.stdout").write_text(q.stdout);(out/"export.stderr").write_text(q.stderr)
                        info["export_exit"]=q.returncode
                    info["seconds"]=monotonic()-t0
                    results.append(info)
                    dest.with_suffix(".receipt.json").write_text(json.dumps(info,indent=2)+"\n")
                    break
                model=cp.CpModel()
                vs=[model.new_bool_var(f"e{i}") for i in range(len(arcs))]
                for i,e in enumerate(arcs):model.add_hint(vs[i],int(e in hint))
                info["degree_cover_hint_sha256"]=screened_record["degree_cover_sha256"]
                outgoing=collections.defaultdict(list);incoming=collections.defaultdict(list);poles=collections.defaultdict(list)
                for i,(a,b) in enumerate(arcs):
                    outgoing[a].append(vs[i]);incoming[b].append(vs[i]);poles[a+b].append(i)
                catalogues,rejected_rows,hall_audit=hall_catalogues(arcs,poles,rt,rh,contracted)
                hall_file=dest.with_suffix(".conditional-hall.json")
                hall_file.write_text(json.dumps(hall_audit,separators=(",",":"))+"\n")
                info.update(conditional_hall_sha256=sha(hall_file.read_bytes()),conditional_hall_rounds=[{k:v for k,v in row.items() if k not in ("rejected_rows","removed_arc_indices")}|dict(rejected_rows=len(row["rejected_rows"]),removed_arcs=len(row["removed_arc_indices"])) for row in hall_audit["rounds"]])
                catalogues,pair_cuts,pair_audit=pair_screen(catalogues,arcs,poles,rt,rh)
                pair_file=dest.with_suffix(".pair-support.json")
                pair_file.write_text(json.dumps(pair_audit,separators=(",",":"))+"\n")
                info.update(pair_support_sha256=sha(pair_file.read_bytes()),pair_cut_groups=len(pair_cuts),pair_cut_literals=pair_audit["selected_cut_literals"],pair_rounds=[{k:v for k,v in row.items() if k not in ("rejected_rows","removed_arc_indices")}|dict(rejected_rows=len(row["rejected_rows"]),removed_arcs=len(row["removed_arc_indices"])) for row in pair_audit["rounds"]])
                incompatible,tested=arc_pair_cuts(catalogues,arcs,poles,renew_if_due)
                # Keep all discovered pairs if within the bounded model size;
                # otherwise the unadded pairs are merely omitted valid cuts.
                by_arc=collections.defaultdict(list)
                for i,j in incompatible:by_arc[i].append(j)
                chosen_pairs=[];added=0
                for i,js in sorted(by_arc.items(),key=lambda x:(-len(x[1]),x[0])):
                    js=js[:max(0,200000-added)]
                    if not js:break
                    model.add_bool_and([vs[j].Not() for j in js]).only_enforce_if(vs[i])
                    chosen_pairs.extend((i,j) for j in js);added+=len(js)
                assert len(chosen_pairs)==len(set(chosen_pairs)) and set(chosen_pairs)<=set(incompatible)
                arc_pair_file=dest.with_suffix(".arc-pair-cuts.json")
                arc_pair_file.write_text(json.dumps(dict(tested_rows=tested,all_pairs=incompatible,added_pairs=chosen_pairs),separators=(",",":"))+"\n")
                info.update(arc_pair_cuts_sha256=sha(arc_pair_file.read_bytes()),arc_pair_tested_rows=tested,arc_pair_candidates=len(incompatible),arc_pair_added=added)
                cm_pairs,cm_unary,cm_audit=conditional_modular_cuts(catalogues,arcs,poles,incompatible,moduli,renew_if_due)
                cm_by=collections.defaultdict(list)
                for i,j in cm_pairs:cm_by[i].append(j)
                cm_added=[]
                for i,js in sorted(cm_by.items(),key=lambda x:(-len(x[1]),x[0])):
                    js=js[:max(0,100000-len(cm_added))]
                    if not js:break
                    model.add_bool_and([vs[j].Not() for j in js]).only_enforce_if(vs[i])
                    cm_added.extend((i,j) for j in js)
                for i in cm_unary:model.add(vs[i]==0)
                assert set(cm_added)<=set(cm_pairs) and not set(cm_added)&set(incompatible)
                cm_file=dest.with_suffix(".conditional-modular.json")
                cm_file.write_text(json.dumps(dict(**cm_audit,all_pairs=cm_pairs,added_pairs=cm_added,unary=cm_unary),separators=(",",":"))+"\n")
                info.update(conditional_modular_sha256=sha(cm_file.read_bytes()),conditional_modular_conditions=cm_audit["tested_conditions"],conditional_modular_candidates=len(cm_pairs),conditional_modular_added=len(cm_added),conditional_modular_unary=len(cm_unary))
                # Every actual cap containing i gives a perfect matching after removing
                # the slots occupied by i and all previously certified conflicts of i.
                # In a bipartite graph with a perfect matching M, a non-M edge belongs
                # to some perfect matching iff it lies on an M-alternating cycle.
                # The SCC test on matched-pair vertices checks exactly this condition.
                active_cd={i for S,ix in poles.items() if catalogues[S] is None for i in ix}
                active_cd.update(i for rows in catalogues.values() if rows is not None for row in rows for i in row)
                old_cd=set(incompatible)|set(cm_pairs)
                cd_pairs,cd_unary,cd_audit=conditional_degree_support(arcs,rt,rh,active_cd,old_cd,cm_unary,renew_if_due)
                cd_by=collections.defaultdict(list)
                for i,j in cd_pairs:cd_by[i].append(j)
                cd_added=[]
                for i,js in sorted(cd_by.items(),key=lambda x:(-len(x[1]),x[0])):
                    js=js[:max(0,100000-len(cd_added))]
                    if not js:break
                    model.add_bool_and([vs[j].Not() for j in js]).only_enforce_if(vs[i])
                    cd_added.extend((i,j) for j in js)
                for i in cd_unary:model.add(vs[i]==0)
                assert set(cd_added)<=set(cd_pairs) and not set(cd_pairs)&old_cd
                cd_file=dest.with_suffix(".conditional-degree.json")
                cd_file.write_text(json.dumps(dict(**cd_audit,active_indices=sorted(active_cd),all_pairs=cd_pairs,added_pairs=cd_added,unary=cd_unary),separators=(",",":"))+"\n")
                info.update(conditional_degree_sha256=sha(cd_file.read_bytes()),conditional_degree_conditions=cd_audit["tested_conditions"],conditional_degree_candidates=len(cd_pairs),conditional_degree_added=len(cd_added),conditional_degree_unary=len(cd_unary))
                pr_pairs,pr_positive,pr_unary,pr_audit=conditional_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs),set(cm_unary)|set(cd_unary),renew_if_due)
                pr_added=[];pr_pos_added=[]
                for records,added,negated in ((pr_pairs,pr_added,True),(pr_positive,pr_pos_added,False)):
                    by=collections.defaultdict(list)
                    for i,j in records:by[i].append(j)
                    for i,js in sorted(by.items(),key=lambda x:(-len(x[1]),x[0])):
                        js=js[:max(0,100000-len(added))]
                        if not js:break
                        model.add_bool_and([vs[j].Not() if negated else vs[j] for j in js]).only_enforce_if(vs[i])
                        added.extend((i,j) for j in js)
                for i in pr_unary:model.add(vs[i]==0)
                pr_file=dest.with_suffix(".conditional-propagation.json")
                pr_file.write_text(json.dumps(dict(**pr_audit,all_pairs=pr_pairs,added_pairs=pr_added,positive=pr_positive,added_positive=pr_pos_added,unary=pr_unary),separators=(",",":"))+"\n")
                info.update(conditional_propagation_sha256=sha(pr_file.read_bytes()),conditional_propagation_conditions=pr_audit["tested_conditions"],conditional_propagation_passes=pr_audit["passes"],conditional_propagation_candidates=len(pr_pairs),conditional_propagation_added=len(pr_added),conditional_propagation_positive=len(pr_positive),conditional_propagation_positive_added=len(pr_pos_added),conditional_propagation_unary=len(pr_unary))
                # Keep the previous model constraints, then add distinct closure deductions only.
                cl_pairs,cl_positive,cl_unary,cl_audit=conditional_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary),renew_if_due,round_limit=8,known_positive=pr_positive)
                assert not set(cl_pairs)&(old_cd|set(cd_pairs)|set(pr_pairs)) and not set(cl_positive)&set(pr_positive)
                cl_added=[];cl_pos_added=[]
                for records,added,negated in ((cl_pairs,cl_added,True),(cl_positive,cl_pos_added,False)):
                    by=collections.defaultdict(list)
                    for i,j in records:by[i].append(j)
                    for i,js in sorted(by.items(),key=lambda x:(-len(x[1]),x[0])):
                        js=js[:max(0,100000-len(added))]
                        if not js:break
                        model.add_bool_and([vs[j].Not() if negated else vs[j] for j in js]).only_enforce_if(vs[i])
                        added.extend((i,j) for j in js)
                for i in cl_unary:model.add(vs[i]==0)
                cl_file=dest.with_suffix(".bidirectional-propagation.json")
                cl_file.write_text(json.dumps(dict(**cl_audit,all_pairs=cl_pairs,added_pairs=cl_added,positive=cl_positive,added_positive=cl_pos_added,unary=cl_unary),separators=(",",":"))+"\n")
                info.update(bidirectional_propagation_sha256=sha(cl_file.read_bytes()),bidirectional_conditions=cl_audit["tested_conditions"],bidirectional_passes=cl_audit["passes"],bidirectional_candidates=len(cl_pairs),bidirectional_added=len(cl_added),bidirectional_positive=len(cl_positive),bidirectional_positive_added=len(cl_pos_added),bidirectional_unary=len(cl_unary))
                wr_records,wr_audit=whole_row_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs)|set(cl_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary)|set(cl_unary),pr_positive+cl_positive,pair_cuts,renew_if_due)
                wr_by={(r["S"],tuple(r["row"])):r for r in wr_records}
                assert len(wr_by)==len(wr_records)
                wr_file=dest.with_suffix(".whole-row-propagation.json")
                wr_file.write_text(json.dumps(dict(**wr_audit,records=wr_records),separators=(",",":"))+"\n")
                info.update(whole_row_propagation_sha256=sha(wr_file.read_bytes()),whole_row_audit=wr_audit)
                # The previous model's row cuts are reconstructed byte for
                # byte before adding any new constraints.
                rm_records,rm_audit=whole_row_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs)|set(cl_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary)|set(cl_unary),pr_positive+cl_positive,pair_cuts,renew_if_due,stronger=True,previous=wr_by)
                rm_by={(r["S"],tuple(r["row"])):r for r in rm_records}
                assert len(rm_by)==len(rm_records)
                for key,r in rm_by.items():
                    old=wr_by.get(key,{})
                    assert not old.get("dead")
                    assert not set(r["negative"])&set(old.get("negative",()))
                    assert not set(r["positive"])&set(old.get("positive",()))
                rm_file=dest.with_suffix(".row-intersection-matching.json")
                rm_file.write_text(json.dumps(dict(**rm_audit,records=rm_records),separators=(",",":"))+"\n")
                info.update(row_intersection_matching_sha256=sha(rm_file.read_bytes()),row_intersection_matching_audit=rm_audit)
                # Preserve both prior row-conditioned cut sets and take only
                # genuinely new deductions under full-row modular screening.
                merged_rows={k:dict(v) for k,v in wr_by.items()}
                for k,r in rm_by.items():
                    old=merged_rows.get(k,{})
                    merged_rows[k]=dict(S=r["S"],row=r["row"],dead=bool(old.get("dead") or r["dead"]),negative=sorted(set(old.get("negative",()))|set(r["negative"])),positive=sorted(set(old.get("positive",()))|set(r["positive"])))
                fm_records,fm_audit=whole_row_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs)|set(cl_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary)|set(cl_unary),pr_positive+cl_positive,pair_cuts,renew_if_due,row_limit=512,round_limit=6,stronger=True,previous=merged_rows,fallback=True)
                fm_by={(r["S"],tuple(r["row"])):r for r in fm_records}
                assert len(fm_by)==len(fm_records)
                for key,r in fm_by.items():
                    old=merged_rows.get(key,{})
                    assert not old.get("dead")
                    assert not set(r["negative"])&set(old.get("negative",()))
                    assert not set(r["positive"])&set(old.get("positive",()))
                fm_file=dest.with_suffix(".fallback-row-modular.json")
                fm_file.write_text(json.dumps(dict(**fm_audit,records=fm_records),separators=(",",":"))+"\n")
                info.update(fallback_row_modular_sha256=sha(fm_file.read_bytes()),fallback_row_modular_audit=fm_audit)
                for k,r in fm_by.items():
                    old=merged_rows.get(k,{})
                    merged_rows[k]=dict(S=r["S"],row=r["row"],dead=bool(old.get("dead") or r["dead"]),negative=sorted(set(old.get("negative",()))|set(r["negative"])),positive=sorted(set(old.get("positive",()))|set(r["positive"])))
                em_records,em_audit=whole_row_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs)|set(cl_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary)|set(cl_unary),pr_positive+cl_positive,pair_cuts,renew_if_due,row_limit=512,round_limit=6,stronger=True,previous=merged_rows,fallback=True,exact_fallback=True)
                em_by={(r["S"],tuple(r["row"])):r for r in em_records}
                assert len(em_by)==len(em_records)
                for key,r in em_by.items():
                    old=merged_rows.get(key,{})
                    assert not old.get("dead")
                    assert not set(r["negative"])&set(old.get("negative",()))
                    assert not set(r["positive"])&set(old.get("positive",()))
                em_file=dest.with_suffix(".exact-residual-support.json")
                em_file.write_text(json.dumps(dict(**em_audit,records=em_records),separators=(",",":"))+"\n")
                info.update(exact_residual_support_sha256=sha(em_file.read_bytes()),exact_residual_support_audit=em_audit)
                for k,r in em_by.items():
                    old=merged_rows.get(k,{})
                    merged_rows[k]=dict(S=r["S"],row=r["row"],dead=bool(old.get("dead") or r["dead"]),negative=sorted(set(old.get("negative",()))|set(r["negative"])),positive=sorted(set(old.get("positive",()))|set(r["positive"])))
                coupled_records,coupled_audit=whole_row_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs)|set(cl_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary)|set(cl_unary),pr_positive+cl_positive,pair_cuts,renew_if_due,row_limit=512,round_limit=6,stronger=True,previous=merged_rows,fallback=True,exact_fallback=True,coupled=True)
                coupled_by={(r["S"],tuple(r["row"])):r for r in coupled_records}
                assert len(coupled_by)==len(coupled_records)
                for key,r in coupled_by.items():
                    old=merged_rows.get(key,{})
                    assert not old.get("dead")
                    assert not set(r["negative"])&set(old.get("negative",()))
                    assert not set(r["positive"])&set(old.get("positive",()))
                coupled_file=dest.with_suffix(".coupled-fallback-support.json")
                coupled_file.write_text(json.dumps(dict(**coupled_audit,records=coupled_records),separators=(",",":"))+"\n")
                info.update(coupled_fallback_support_sha256=sha(coupled_file.read_bytes()),coupled_fallback_support_audit=coupled_audit)
                for k,r in coupled_by.items():
                    old=merged_rows.get(k,{})
                    merged_rows[k]=dict(S=r["S"],row=r["row"],dead=bool(old.get("dead") or r["dead"]),negative=sorted(set(old.get("negative",()))|set(r["negative"])),positive=sorted(set(old.get("positive",()))|set(r["positive"])))
                wide_records,wide_audit=whole_row_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs)|set(cl_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary)|set(cl_unary),pr_positive+cl_positive,pair_cuts,renew_if_due,row_limit=512,round_limit=6,stronger=True,previous=merged_rows,fallback=True,exact_fallback=True,coupled=True,wide_coupled=True)
                wide_by={(r["S"],tuple(r["row"])):r for r in wide_records}
                assert len(wide_by)==len(wide_records)
                for key,r in wide_by.items():
                    old=merged_rows.get(key,{})
                    assert not old.get("dead")
                    assert not set(r["negative"])&set(old.get("negative",()))
                    assert not set(r["positive"])&set(old.get("positive",()))
                wide_file=dest.with_suffix(".mitm-coupled-support.json")
                wide_file.write_text(json.dumps(dict(**wide_audit,records=wide_records),separators=(",",":"))+"\n")
                info.update(mitm_coupled_support_sha256=sha(wide_file.read_bytes()),mitm_coupled_support_audit=wide_audit)
                for k,r in wide_by.items():
                    old=merged_rows.get(k,{})
                    merged_rows[k]=dict(S=r["S"],row=r["row"],dead=bool(old.get("dead") or r["dead"]),negative=sorted(set(old.get("negative",()))|set(r["negative"])),positive=sorted(set(old.get("positive",()))|set(r["positive"])))
                diverse_records,diverse_audit=whole_row_propagation(catalogues,arcs,poles,rt,rh,old_cd|set(cd_pairs)|set(pr_pairs)|set(cl_pairs),set(cm_unary)|set(cd_unary)|set(pr_unary)|set(cl_unary),pr_positive+cl_positive,pair_cuts,renew_if_due,row_limit=512,round_limit=6,stronger=True,previous=merged_rows,fallback=True,exact_fallback=True,coupled=True,wide_coupled=True,row_offset=1024,diverse=True)
                diverse_by={(r["S"],tuple(r["row"])):r for r in diverse_records}
                assert len(diverse_by)==len(diverse_records) and not set(diverse_by)&set(merged_rows)
                diverse_file=dest.with_suffix(".diverse-row-support.json")
                diverse_file.write_text(json.dumps(dict(**diverse_audit,records=diverse_records),separators=(",",":"))+"\n")
                info.update(diverse_row_support_sha256=sha(diverse_file.read_bytes()),diverse_row_support_audit=diverse_audit)
                degree_out=collections.defaultdict(list);degree_in=collections.defaultdict(list)
                fallback_constraint_groups={}
                lookup={e:i for i,e in enumerate(arcs)}
                for i,(a,b) in enumerate(arcs):
                    if a<b and (b,a) in lookup:model.add(vs[i]+vs[lookup[b,a]]<=1)
                # Every pole has exact integer weights, regardless of LCM size.
                # Each row has coefficients in [-16,16]; no big-integer value
                # ever enters the solver's machine-integer coefficient fields.
                pole_desc=[];carry_count=0;direct_count=0;congruence_count=0;channel_poles=0;channel_rows=0;channel_records=[]
                for S,ix in sorted(poles.items()):
                    L=math.lcm(*(abs(arcs[i][1]-arcs[i][0]) for i in ix))
                    w=[L//(arcs[i][1]-arcs[i][0]) for i in ix]
                    groups=collections.defaultdict(list)
                    for i,q in zip(ix,w):groups[abs(arcs[i][1]-arcs[i][0])].append((i,q))
                    rows=catalogues[S]
                    if rows is not None:
                        weight=dict(zip(ix,w))
                        assert all(sum(weight[i] for i in row)==0 and len({abs(arcs[i][1]-arcs[i][0]) for i in row})==len(row) for row in rows)
                        ys=[model.new_bool_var(f"row{S}_{j}") for j in range(len(rows))]
                        model.add_exactly_one(ys)
                        support=collections.defaultdict(list)
                        for row,y in zip(rows,ys):
                            bad=pair_cuts.get((S,row),())
                            if bad:model.add(sum(vs[i] for i in bad)==0).only_enforce_if(y)
                            extra=wr_by.get((S,tuple(row)))
                            if extra is not None:
                                if extra["dead"]:model.add(y==0)
                                else:
                                    if extra["negative"]:model.add_bool_and([vs[i].Not() for i in extra["negative"]]).only_enforce_if(y)
                                    if extra["positive"]:model.add_bool_and([vs[i] for i in extra["positive"]]).only_enforce_if(y)
                            extra=rm_by.get((S,tuple(row)))
                            if extra is not None:
                                if extra["dead"]:model.add(y==0)
                                else:
                                    if extra["negative"]:model.add_bool_and([vs[i].Not() for i in extra["negative"]]).only_enforce_if(y)
                                    if extra["positive"]:model.add_bool_and([vs[i] for i in extra["positive"]]).only_enforce_if(y)
                            extra=fm_by.get((S,tuple(row)))
                            if extra is not None:
                                if extra["dead"]:model.add(y==0)
                                else:
                                    if extra["negative"]:model.add_bool_and([vs[i].Not() for i in extra["negative"]]).only_enforce_if(y)
                                    if extra["positive"]:model.add_bool_and([vs[i] for i in extra["positive"]]).only_enforce_if(y)
                            extra=em_by.get((S,tuple(row)))
                            if extra is not None:
                                if extra["dead"]:model.add(y==0)
                                else:
                                    if extra["negative"]:model.add_bool_and([vs[i].Not() for i in extra["negative"]]).only_enforce_if(y)
                                    if extra["positive"]:model.add_bool_and([vs[i] for i in extra["positive"]]).only_enforce_if(y)
                            extra=coupled_by.get((S,tuple(row)))
                            if extra is not None:
                                if extra["dead"]:model.add(y==0)
                                else:
                                    if extra["negative"]:model.add_bool_and([vs[i].Not() for i in extra["negative"]]).only_enforce_if(y)
                                    if extra["positive"]:model.add_bool_and([vs[i] for i in extra["positive"]]).only_enforce_if(y)
                            extra=wide_by.get((S,tuple(row)))
                            if extra is not None:
                                if extra["dead"]:model.add(y==0)
                                else:
                                    if extra["negative"]:model.add_bool_and([vs[i].Not() for i in extra["negative"]]).only_enforce_if(y)
                                    if extra["positive"]:model.add_bool_and([vs[i] for i in extra["positive"]]).only_enforce_if(y)
                            extra=diverse_by.get((S,tuple(row)))
                            if extra is not None:
                                if extra["dead"]:model.add(y==0)
                                else:
                                    if extra["negative"]:model.add_bool_and([vs[i].Not() for i in extra["negative"]]).only_enforce_if(y)
                                    if extra["positive"]:model.add_bool_and([vs[i] for i in extra["positive"]]).only_enforce_if(y)
                            for i in row:
                                support[i].append(y)
                                a,b=arcs[i]
                                degree_out[a].append(y);degree_in[b].append(y)
                        for i in ix:model.add(vs[i]==sum(support[i]))
                        channel_poles+=1;channel_rows+=len(rows)
                        channel_records.append(dict(S=S,indices=ix,rows=rows))
                        pole_desc.append(dict(S=S,indices=ix,lcm=str(L),weights=list(map(str,w)),exact_rows=True))
                        renew_if_due()
                        continue
                    for i in ix:
                        a,b=arcs[i];degree_out[a].append(vs[i]);degree_in[b].append(vs[i])
                    renew_if_due()
                    k=n_digits(w);ds=[digits(q,k) for q in w]
                    assert all(sum(v*base_digit**j for j,v in enumerate(d))==q for q,d in zip(w,ds))
                    # Use direct exact integer equalities whenever aggregate
                    # coefficient magnitude is safely below the int64 limit.
                    fallback_start=len(model.proto.constraints)
                    direct=sum(map(abs,w))<=2**50
                    if direct:
                        model.add(sum(vs[i]*q for i,q in zip(ix,w))==0)
                        direct_count+=1
                    else:
                        carry=[0]+[model.new_int_var(-len(rt),len(rt),f"c{S}_{j}") for j in range(1,k)]+[0]
                        carry_count+=k-1
                        for j in range(k):
                            model.add(sum(ds[h][j]*vs[i] for h,i in enumerate(ix))+carry[j]==base_digit*carry[j+1])
                    # Redundant exact modular rows expose prime-power
                    # constraints to propagation without waiting for carries.
                    cuts=[]
                    for m in moduli({abs(arcs[i][1]-arcs[i][0]) for i in ix}):
                        assert L%m==0
                        rr=[(q+m//2)%m-m//2 for q in w]
                        assert all((q-r)%m==0 for q,r in zip(w,rr))
                        if not any(rr):continue
                        lo=sum(min(0,r) for r in rr);hi=sum(max(0,r) for r in rr)
                        z=model.new_int_var(-((-lo)//m),hi//m,f"q{S}_{m}")
                        model.add(sum(vs[i]*r for i,r in zip(ix,rr) if r)==m*z)
                        cuts.append(m);congruence_count+=1
                    fallback_constraint_groups[S]=list(range(fallback_start,len(model.proto.constraints)))
                    pole_desc.append(dict(S=S,indices=ix,lcm=str(L),weights=list(map(str,w)),digits=k,direct=direct,moduli=cuts))
                for a in rt:model.add_exactly_one(degree_out[a])
                for b in rh:model.add_exactly_one(degree_in[b])
                info["cycle_rejected_rows"]=rejected_rows
                channel_file=dest.with_suffix(".row-channels.json")
                channel_file.write_text(json.dumps(channel_records,separators=(",",":"))+"\n")
                info.update(channel_poles=channel_poles,channel_rows=channel_rows,channel_sha256=sha(channel_file.read_bytes()),fallback_poles=len(poles)-channel_poles)
                assert channel_poles>0
                # Contract the fixed neutral forest. A single circuit using
                # exactly five end-to-start virtual arcs forbids isolated
                # physical cycles, and is possible for any five disjoint paths
                # by joining their endpoints cyclically.
                unique=sorted(set(roots));label={r:i for i,r in enumerate(unique)}
                assert len(unique)==len(rt)+5
                start=[label[roots[j]] for j in starts];end=[label[roots[j]] for j in ends]
                assert len(set(start))==len(set(end))==5
                circuit=[(label[contracted[a]],label[contracted[b]],vs[i]) for i,(a,b) in enumerate(arcs)]
                closure=[]
                for a in end:
                    for b in start:
                        if a!=b:
                            v=model.new_bool_var(f"close{a}_{b}")
                            circuit.append((a,b,v));closure.append((a,b,v))
                for a in end:model.add(sum(v for u,b,v in closure if u==a)==1)
                for b in start:model.add(sum(v for a,u,v in closure if u==b)==1)
                missing=set(range(len(unique)))-{q for a,b,v in circuit for q in (a,b)}
                if missing:
                    off=model.new_bool_var("off");model.add(off==0)
                    for q in sorted(missing):circuit.append((q,(q+1)%len(unique),off))
                model.add_circuit(circuit)
                # Select one of the universal closures, rejecting permutations
                # with impossible self-closures in an already contracted path.
                admissible=[V for V in V_family if all(end[j]!=start[V[j]] for j in range(5))]
                selectors=[model.new_bool_var(f"universal_closure{j}") for j in range(len(admissible))]
                model.add(sum(selectors)==1)
                for a,b,v in closure:
                    model.add(v==sum(sel for V,sel in zip(admissible,selectors) if start[V[end.index(a)]]==b))
                renew_if_due()
                assert not model.validate(),model.validate()
                pb=dest.with_suffix(".pb")
                assert model.export_to_file(str(pb))
                info.update(fixed_slots=2*len(flat),residual_arcs=len(arcs),residual_slots=2*len(rt),poles=len(pole_desc),carry_variables=carry_count,direct_poles=direct_count,congruence_rows=congruence_count,closure_family_size=len(admissible),contracted_components=len(unique),model_sha256=sha(pb.read_bytes()),model_variables=len(model.proto.variables),model_constraints=len(model.proto.constraints))
                stage="serialize_model"
                assert all(type(k) in (int,tuple) and type(v) is int for k,v in contracted.items())
                component_records=[[list(k) if type(k) is tuple else k,v] for k,v in sorted(contracted.items(),key=lambda kv:(type(kv[0]).__name__,repr(kv[0])))]
                desc=dict(fixed=fixed,arcs=arcs,poles=pole_desc,residual_tails=rt,residual_heads=rh,components=component_records,starts=start,ends=end,closure_family=admissible)
                model_text=json.dumps(desc,separators=(",",":"))+"\n"
                restored={tuple(k) if type(k) is list else k:v for k,v in json.loads(model_text)["components"]}
                assert restored==contracted and len(restored)==len(component_records), "component-label roundtrip failed"
                dest.with_suffix(".model.json").write_text(model_text)
                info["component_label_roundtrip"]=True
                info["model_description_sha256"]=sha(dest.with_suffix(".model.json").read_bytes())
                # Distinct complete model, not a replay of an unchanged incumbent.
                assert info["model_sha256"] not in prior_model_hashes
                assert len(fallback_constraint_groups)==info["fallback_poles"]
                stage="exact_new_geometry"
                renew_if_due()
                solver=cp.CpSolver()
                solver.parameters.max_time_in_seconds=240
                solver.parameters.num_search_workers=4
                solver.parameters.random_seed=316208+C*10+core
                status=solver.solve(model)
                assert status!=cp.MODEL_INVALID,solver.solution_info()
                info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,branches=solver.num_branches,conflicts=solver.num_conflicts,solver_response=solver.response_stats())
                if True: # Retain unchanged independent verification/promotion path.
                    renew_if_due()
                    if status in (cp.OPTIMAL,cp.FEASIBLE):
                        stage="save_raw"
                        selected=[e for e,v in zip(arcs,vs) if solver.value(v)]
                        selected_closure=[(a,b) for a,b,v in closure if solver.value(v)]
                        raw=dest.with_suffix(".selected.json")
                        raw.write_text(json.dumps(dict(fixed=fixed,selected=selected,closure=selected_closure),indent=2)+"\n")
                        info["raw_selected_sha256"]=sha(raw.read_bytes())
                        stage="independent_rational_forest"
                        assert collections.Counter(a for a,b in selected)==collections.Counter(rt)
                        assert collections.Counter(b for a,b in selected)==collections.Counter(rh)
                        assert len(selected_closure)==5 and {a for a,b in selected_closure}==set(end) and {b for a,b in selected_closure}==set(start)
                        by=collections.defaultdict(list)
                        for a,b in selected:by[a+b].append((a,b))
                        # Independent Fraction arithmetic and union-find replay;
                        # no reliance on the carry equations or solver verdict.
                        all_edges,_components,_roots=replay(fixed+sorted(by.items()))
                        assert len(all_edges)==n
                        assert collections.Counter(a for a,b in all_edges)==collections.Counter(outs)
                        assert collections.Counter(b for a,b in all_edges)==collections.Counter(ins)
                        info["exact_residual_forest_verified"]=True
                        stage="physical_and_48_path_replay"
                        native.phys.save_incumbent(info,dest,all_edges)
                        if info["cap_full_replay"]:
                            stage="export"
                            q=subprocess.run([sys.executable,str(root/"cap-prefix-review/export_mixed_q.py"),str(dest.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],cwd=root,env=env,capture_output=True,text=True,timeout=50)
                            (out/"export.stdout").write_text(q.stdout);(out/"export.stderr").write_text(q.stderr)
                            info["export_exit"]=q.returncode
            except Exception as err:
                info.update(failure_stage=stage,error=type(err).__name__+": "+str(err))
                dest.with_suffix(".exception.txt").write_text(traceback.format_exc())
            # Preserve raw candidates and exceptions even if replay fails.
            info["seconds"]=monotonic()-t0
            results.append(info)
            dest.with_suffix(".receipt.json").write_text(json.dumps(info,indent=2)+"\n")
            print("RESULT="+json.dumps(info),flush=True)
            if info.get("raw_selected_sha256"):break
        if not results:results=list(screened)
        (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
        state["latest_new_geometry_results"]="cap-search/successor-20261214-affine-quotient-98/results.json"
        state["latest_geometry_screen"]="cap-search/successor-20261214-affine-quotient-98/geometry-screen.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]=("Verify actual exported proof with current unmodified lint and official checker; obtain independent same-bytes review, then hand off to established publisher." if any(r["cap_full_replay"] for r in results) else "An exact upper cap requires actual lower witnesses, all48 complete replays and Q orbit checks." if state["upper_cap_found"] else "Review the exact quotient map, coefficient aggregation, exhaustive controls and actual solver receipt. If no cap, investigate nonbinary catalogue or modular consistency rather than repeating the quotient model. Diagnostic statuses are not formal exclusions.")
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# Exact affine quotient and CRT coefficient aggregation on frozen C126\n\nGeneration 97 completed at 58b43752da35d0d70dd4817312421d42b7b7ff79 with UNKNOWN. Read all 308 actual receipt/result files and checked exact predecessor hashes before claiming. No new formal exclusion follows.\n\nUse the full provenance-verified GF(2) RREF. Each original arc bit is a constant or an affine expression in the free variables. Equal masks share a Boolean representative, possibly complemented; the remaining independent parity equations constrain those representatives. Exact degree, reverse-arc and Hall projection constraints are lifted through the map. For each original integer pole equation aggregate coefficients and constant term before applying the same CRT moduli. Their product exceeds the original absolute-sum bound, so the reduced congruences are exactly equivalent. Exhaustive controls compare every lifted solution with the original rational arithmetic. The old model is not solved again. Physical and 48-path replay and export remain unchanged. UNKNOWN and diagnostic INFEASIBLE are not formal exclusions. Independent external review remains necessary.\n\n"+json.dumps(dict(screened=screened,chosen=chosen,prior_automaton_review=automaton_review,prior_crt_review=crt_review,gf2_controls=len(gf_controls),quotient_controls=quotient_controls,forest_controls=forest_controls,controls=propagation_controls,results=results),indent=2)+"\n\nNext: "+state["next"]+"\n"
        (out/"REPORT.md").write_text(report)
        renew_if_due()
        oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
        assert head(BRANCH)==BASE
        # Avoid individual GitHub blob limits; preserve byte-identical source data.
        import gzip
        packed={}
        for p in sorted(out.rglob("*")):
            if not p.is_file() or p.stat().st_size<=32*1024*1024: continue
            raw=p.read_bytes(); z=gzip.compress(raw,compresslevel=6,mtime=0)
            parts=[]
            for i in range(0,len(z),24*1024*1024):
                part=p.with_name(p.name+".gz.part%03d"%(i//(24*1024*1024)))
                part.write_bytes(z[i:i+24*1024*1024]);parts.append(str(part.relative_to(research)))
            assert gzip.decompress(b"".join((research/q).read_bytes() for q in parts))==raw
            packed[str(p.relative_to(research))]={"sha256":sha(raw),"bytes":len(raw),"gzip_sha256":sha(z),"parts":parts}
            p.unlink()
        (out/"PACKED.json").write_text(json.dumps(packed,indent=2,sort_keys=True)+"\n")
        manifest={str(p.relative_to(research)):sha(p.read_bytes()) for p in sorted(out.rglob("*")) if p.is_file()}
        (out/"MANIFEST.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
        git(research,"add","--",str(out.relative_to(research)),DIR+"STATE.json")
        git(research,"commit","-q","-m","Search frozen C126 with exact affine quotient and aggregated CRT coefficients")
        c=git(research,"rev-parse","HEAD").stdout.strip()
        assert git(research,"rev-parse","HEAD^").stdout.strip()==BASE
        push=git(research,"push","origin","HEAD:refs/heads/"+BRANCH,check=False)
        # Read only retries after either a successful or ambiguous push; never resend it.
        import time
        for attempt in range(8):
            observed=head(BRANCH)
            if observed==c:break
            if observed!=BASE:raise RuntimeError("Research branch moved to another writer")
            time.sleep(2)
        assert observed==c, ("Research push not verified",push.returncode,observed)
        for attempt in range(5):
            fetched=git(research,"fetch","--no-tags","--depth=1","origin","refs/heads/"+BRANCH,check=False)
            if fetched.returncode==0 and git(research,"rev-parse","FETCH_HEAD").stdout.strip()==c:break
            time.sleep(2)
        assert fetched.returncode==0 and git(research,"rev-parse","FETCH_HEAD").stdout.strip()==c
        for rel,h in manifest.items():
            assert git(research,"rev-parse",c+":"+rel).stdout.strip()==blob((research/rel).read_bytes()) and sha((research/rel).read_bytes())==h
        for rel,entry in packed.items():
            z=b"".join(subprocess.check_output(["git","show",c+":"+q],cwd=research,env=gitenv) for q in entry["parts"])
            assert sha(z)==entry["gzip_sha256"] and sha(gzip.decompress(z))==entry["sha256"]
        p=str((out/"REPORT.md").relative_to(research));got,_=read(p,c);assert got==(out/"REPORT.md").read_bytes()
        checkpoint={"commit":c,"path":p};print("CHECKPOINT="+json.dumps(checkpoint),flush=True)
    finally:
        if generation is not None:print("RELEASE="+json.dumps(transition("release",checkpoint),sort_keys=True),flush=True)
