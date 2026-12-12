"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="c6049f274fa03904a587f8ec6ab8b357a026bd11"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
# Reviewed one-commit fast-forward of W09: only MO503885 acceptance/publication
# audit fields changed in STATE.json; the MO316208 checkpoint and all proof inputs
# remain pinned at PARENT. Keep the exact current branch fence independent.
W09_HEAD="29e09a853d2525b3fd034023e294cbe5d5860701"
OLD_CHECKPOINT={"commit":BASE,"path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261212-c96-mdd-53/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261212-c96-mdd-54"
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
        own_runs=api("actions/runs?branch="+urllib.parse.quote(support_this.removeprefix("refs/heads/"),safe="")+"&per_page=30")["workflow_runs"]
        if any(w["status"]!="completed" and str(w["id"])!=os.environ["GITHUB_RUN_ID"] for w in own_runs):
            raise RuntimeError("Overlapping same-host continuation")
        if not any(w["id"]==48887260297 and w["head_sha"]=="2ec441866343ab0cf8c630960c1ac37d25a00d2a" and w["status"]=="completed" and w["conclusion"]=="failure" for w in own_runs):raise RuntimeError("Failed preflight terminal evidence changed")
        if not any(w["id"]==48877270397 and w["head_sha"]=="5991e8e166296dd137f5949f1b2901ab48d356f5" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Predecessor terminal evidence changed")
        if not any(w["id"]==48896033364 and w["head_sha"]=="6a26d447979f82a197aa7f6addb78f4b948830e6" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("C88 exact successor terminal evidence changed")
        if not any(w["id"]==48904743707 and w["head_sha"]=="9b6a359e580b4809e1cdde6601d638fb9de87fcf" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 52 host receipt missing")
        if not any(w["id"]==48911784235 and w["head_sha"]=="6f4f88d53d138282cfb057ccbaa795cbde2e8e2c" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 53 terminal receipt missing")
        runs=api("actions/runs?branch="+urllib.parse.quote(known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in runs) or not any(w["id"]==47513069389 and w["head_sha"]=="4c7526068458e96c35fbaf01b305277047e1f297" and w["conclusion"]=="success" for w in runs):raise RuntimeError("Retired parent host terminal evidence changed")
    record=ops["tasks"][KEY]
    if claim:
        if live(record,now) or record["expires_at"] is not None or record["generation"]!=53 or record["run_id"]!="mo316208-cap-auto-20261212-c96-mdd-53" or record["checkpoint"]!=OLD_CHECKPOINT:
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
    git(research,"fetch","--no-tags","--depth=128","origin","refs/heads/"+OLD_BRANCH)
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
    # Reconstruct the C84 catalogue independently, including its prior fallback pole.
    latest48=root/"cap-search"/"successor-20261211-c84-48"
    for rel,h in json.loads((latest48/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    stem48=latest48/"unfixed-C84-core5"
    last48=json.loads((latest48/"results.json").read_text())
    assert len(last48)==1
    prev48=last48[0]
    assert prev48==json.loads(stem48.with_suffix(".receipt.json").read_text())
    assert (prev48["C"],prev48["shift"],prev48["sink"],prev48["core_id"],prev48["mask"])==(84,20,30,5,0)
    assert prev48["status"]=="UNKNOWN" and prev48["fallback_poles"]==1
    assert (prev48["initial_arcs"],prev48["retained_arcs"],prev48["channel_poles"],prev48["channel_rows"])==(4164,1372,136,14705)
    assert not prev48["exact_upper_verified"] and not prev48["cap_full_replay"] and not prev48["formal_exclusion"]
    assert sha((latest48/"guarded-runner.py").read_bytes())==prev48["source_sha256"]
    for suffix,key in ((".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256")):
        assert sha(stem48.with_suffix(suffix).read_bytes())==prev48[key]
    for rel,h in json.loads((latest48/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    # Reconcile the complete C84 catalogue and C88 diagnostic run, before acquiring ownership.
    latest49=root/"cap-search"/"successor-20261211-c84-full-catalogue-49"
    latest50=root/"cap-search"/"successor-20261211-c88-50"
    for previous in (latest49,latest50):
        for rel,h in json.loads((previous/"MANIFEST.json").read_text()).items():
            raw=(research/rel).read_bytes()
            assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
        for rel,h in json.loads((previous/"frozen-inputs.json").read_text()).items():
            assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    last49=json.loads((latest49/"results.json").read_text())
    assert len(last49)==1
    prev49=last49[0]
    assert prev49==json.loads((latest49/"unfixed-C84-core5-full-catalogue-cover.receipt.json").read_text())
    assert prev49["C"]==84 and prev49["status"]=="EXHAUSTED" and prev49["nonempty_rows"]==23863 and prev49["leaves"]==0
    assert not prev49["exact_upper_verified"] and not prev49["cap_full_replay"] and not prev49["formal_exclusion"]
    assert sha((latest49/"guarded-runner.py").read_bytes())==prev49["source_sha256"]
    assert sha((latest49/"complete-neutral-rows.json").read_bytes())==prev49["complete_catalogue_sha256"]
    stem50=latest50/"unfixed-C88-core5"
    last50=json.loads((latest50/"results.json").read_text())
    # Run 48887260297 failed before ownership or computation: the archived
    # results.json is a single-element list, not the REPORT.md wrapper.
    assert isinstance(last50,list) and len(last50)==1
    prev50=last50[0]
    assert prev50==json.loads(stem50.with_suffix(".receipt.json").read_text())
    assert (prev50["C"],prev50["shift"],prev50["sink"],prev50["core_id"],prev50["mask"])==(88,20,30,5,0)
    assert prev50["status"]=="UNKNOWN" and prev50["fallback_poles"]==3
    assert (prev50["initial_arcs"],prev50["retained_arcs"],prev50["channel_poles"],prev50["channel_rows"])==(4696,1649,142,24265)
    assert not prev50["exact_upper_verified"] and not prev50["cap_full_replay"] and not prev50["formal_exclusion"]
    assert prev50["model_sha256"]=="7bd91cc2d1cd5bb7df89d192935f04646a90d6d95cf9fb36cbe9067866a6b8ff"
    assert sha((latest50/"guarded-runner.py").read_bytes())==prev50["source_sha256"]
    for suffix,key in ((".pb","model_sha256"),(".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256")):
        assert sha(stem50.with_suffix(suffix).read_bytes())==prev50[key]
    # Reconcile the last complete C88 result and all immutable inputs before new work.
    latest51=root/"cap-search"/"successor-20261211-c88-mitm-51"
    last51=json.loads((latest51/"results.json").read_text())
    assert isinstance(last51,list) and len(last51)==1
    prev51=last51[0]
    assert prev51==json.loads((latest51/"unfixed-C88-core5-full-catalogue-cover.receipt.json").read_text())
    assert (prev51["C"],prev51["core_id"],prev51["status"],prev51["nonempty_rows"],prev51["leaves"])==(88,5,"EXHAUSTED",54415,0)
    assert not prev51["exact_upper_verified"] and not prev51["cap_full_replay"] and not prev51["formal_exclusion"]
    for rel,h in json.loads((latest51/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest51/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    assert sha((latest51/"complete-neutral-rows.json").read_bytes())==prev51["complete_catalogue_sha256"]
    # C96 was only a diagnostic CP-SAT UNKNOWN. Reuse its frozen model
    # and replay necessary arithmetic support, not the diagnostic cuts.
    stem96=latest44/"unfixed-C96-core5"
    assert (prev44["C"],prev44["shift"],prev44["sink"],prev44["core_id"],prev44["mask"])==(96,20,30,5,0)
    assert (prev44["initial_arcs"],prev44["retained_arcs"],prev44["channel_poles"],prev44["channel_rows"],prev44["fallback_poles"])==(5856,2229,138,16230,23)
    for suffix,key in ((".model.json","model_description_sha256"),(".pruning.json","pruning_sha256"),(".row-channels.json","channel_sha256")):
        assert sha(stem96.with_suffix(suffix).read_bytes())==prev44[key]
    # Gen52 exhausted its row-storage budget, not its search space.
    latest52=root/"cap-search"/"successor-20261211-c96-mitm-52"
    last52=json.loads((latest52/"results.json").read_text())
    assert isinstance(last52,list) and len(last52)==1
    prev52=last52[0]
    assert prev52==json.loads((latest52/"unfixed-C96-core5-full-catalogue-cover.receipt.json").read_text())
    assert (prev52["C"],prev52["shift"],prev52["sink"],prev52["core_id"],prev52["status"],prev52["failure_stage"],prev52["error"])==(96,20,30,5,"BUDGET","mitm_relaxed_catalogue","single-pole row budget")
    assert not prev52["exact_upper_verified"] and not prev52["cap_full_replay"] and not prev52["formal_exclusion"]
    assert prev52["source_sha256"]=="77795e39a3350f9450fa0db9e61bf9dda590455d02fb67ac9a94008af4e271ed"
    assert sha((latest52/"guarded-runner.py").read_bytes())==prev52["source_sha256"]
    for rel,h in json.loads((latest52/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest52/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    prev_counts={r["S"]:r["neutral_rows"] for r in json.loads((latest52/"per-pole-progress.json").read_text())}
    assert max(prev_counts)==91
    solver_tag="C96 exact split-prefix-suffix integer decision diagrams with physical circuit"
    # The preceding MDD attempt failed before building any actual pole diagram.
    latest53=root/"cap-search"/"successor-20261212-c96-mdd-53"
    last53=json.loads((latest53/"results.json").read_text())
    assert isinstance(last53,list) and len(last53)==1
    prev53=last53[0]
    old_receipt=latest53/"unfixed-C96-core5-exact-mdd.receipt.json"
    assert prev53==json.loads(old_receipt.read_text())
    assert (prev53["C"],prev53["shift"],prev53["sink"],prev53["core_id"],prev53["status"],prev53["failure_stage"],prev53["error"])==(96,20,30,5,"ERROR","exact_mdd_construction","ModuleNotFoundError: No module named 'ortools'")
    assert not prev53["exact_upper_verified"] and not prev53["cap_full_replay"] and not prev53["formal_exclusion"]
    assert "mdd_states" not in prev53 and "model_sha256" not in prev53 and not (latest53/"exact-mdd.jsonl").exists()
    assert sha((latest53/"guarded-runner.py").read_bytes())==prev53["source_sha256"]=="d637f0a71e1d33df7802e056692e0d54c272d0e5399c3e831d74d9a6d8a56a56"
    for rel,h in json.loads((latest53/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest53/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h, ("Previously reconciled frozen input changed",rel)
    permitted_failed_receipts={str(p.relative_to(research)) for p in (latest53/"results.json",old_receipt)}
    actual_receipts=0
    for rel,hsh in deps.items():
        p=research/rel
        if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
            raw=p.read_bytes()
            assert sha(raw)==hsh
            actual_receipts+=1
            for rec in objects(json.loads(raw)):
                if rec.get("solver")==solver_tag:
                    assert rel in permitted_failed_receipts and rec==prev53, ("historical exact-catalogue algorithm overlap",rel)
                assert not rec.get("exact_upper_verified",False) and not rec.get("cap_full_replay",False)
    assert actual_receipts==216, ("Receipt census changed",actual_receipts)
    print("ACTUAL_RECEIPTS_RECONCILED="+str(actual_receipts),flush=True)
    import collections, fractions, itertools, math, random
    sys.path.insert(0,str(root/"cap-search"))
    import any_circuit_search as phys
    # Verify current ownership and all archived actual receipts before installing
    # a missing dependency; no claim or mathematical search has started yet.
    oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),True)
    assert phys.ORTOOLS_VERSION=="9.15.6755"
    subprocess.run([sys.executable,"-m","pip","install","--disable-pip-version-check","ortools=="+phys.ORTOOLS_VERSION],env=env,check=True,timeout=180)
    cp_preflight,engine_preflight=phys.load_engine()
    assert {"cp_model.py","cp_model_helper"}<=set(engine_preflight) and all(len(h)==64 for h in engine_preflight.values())
    smoke_status={}
    for value,expected in [(1,cp_preflight.OPTIMAL),(0,cp_preflight.INFEASIBLE)]:
        smoke=cp_preflight.CpModel();x=smoke.new_int_var(0,1,"x");y=smoke.new_int_var(0,1,"y")
        smoke.add_automaton([x,y],0,[2],[(0,0,1),(1,1,2)])
        smoke.add(x==0);smoke.add(y==value)
        assert not smoke.validate(),smoke.validate()
        ss=cp_preflight.CpSolver();ss.parameters.max_time_in_seconds=5;ss.parameters.num_search_workers=1
        got=ss.solve(smoke);assert got==expected,(value,ss.status_name(got))
        smoke_status[str(value)]=ss.status_name(got)
    assert phys.load_engine()[1]==engine_preflight
    dependency_preflight=dict(version=phys.ORTOOLS_VERSION,engine_sha256=engine_preflight,automaton_smoke=smoke_status,predecessor_failure=prev53["error"],predecessor_checkpoint=BASE,actual_receipts=actual_receipts)
    print("DEPENDENCY_PREFLIGHT="+json.dumps(dependency_preflight,sort_keys=True),flush=True)
    generation=None;checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261212-c96-mdd-54"
        out.mkdir(exist_ok=False)
        claim_time=monotonic()
        def renew_if_due():
            global claim_time
            if monotonic()-claim_time>=300:
                receipt=transition("heartbeat")
                with (out/"heartbeats.jsonl").open("a") as f:f.write(json.dumps(receipt)+"\n")
                claim_time=monotonic()
        def write(p,v):
            p.write_text(json.dumps(v,indent=2,sort_keys=True)+"\n")
        (out/"history.txt").write_text(history)
        write(out/"claim.json",claim)
        write(out/"dependency-preflight.json",dependency_preflight)
        write(out/"frozen-inputs.json",deps)
        shutil.copyfile(__file__,out/"guarded-runner.py")
        def extend(nxt,edges):
            # Independent directed traversal, not the previous union-find
            # forest guard or any OR-Tools circuit constraint.
            q=dict(nxt); heads=set(q.values())
            for a,b in edges:
                if a in q or b in heads or a==b:return None
                q[a]=b;heads.add(b)
                cur=b
                while cur in q:
                    if cur==a:return None
                    cur=q[cur]
                if cur==a:return None
            return q
        class Budget(Exception):pass
        def make_mdd(es,heartbeat=lambda:None,deadline=None):
            # The sole state invariant is the exact signed numerator accumulated
            # over the chosen distinct-span groups. Each path chooses at most
            # one orientation of each span. An accepted path is exactly a
            # neutral subset: start=0, step adds L/(b-a), final=0.
            # Left prefix reachable sums and right suffix needed sums are
            # constructed separately; intersecting at the midpoint and
            # propagating both directions retains all and only feasible states.
            if deadline is None:deadline=monotonic()+60
            es=sorted(es)
            byspan=collections.defaultdict(list)
            L=math.lcm(*(abs(b-a) for a,b in es))
            for a,b in es:byspan[abs(b-a)].append((a,b))
            groups=[[(0,0,None)]+[(1 if b>a else 2,L//(b-a),(a,b)) for a,b in g] for d,g in sorted(byspan.items())]
            left=[];right=[];lp=rp=1
            for g in sorted(groups,key=len,reverse=True):
                if lp<=rp:left.append(g);lp*=len(g)
                else:right.append(g);rp*=len(g)
            if max(lp,rp)>2000000:raise Budget("balanced half reachability budget")
            groups=left+right;mid=len(left);n=len(groups)
            def check():
                if monotonic()>=deadline:raise Budget("decision diagram time budget")
                heartbeat()
            P=[{0}]
            for g in left:
                P.append({p+w for p in P[-1] for c,w,e in g})
                check()
            B=[None]*(len(right)+1);B[-1]={0}
            for j in range(len(right)-1,-1,-1):
                B[j]={p-w for p in B[j+1] for c,w,e in right[j]}
                check()
            good=[None]*(n+1);good[mid]=P[-1]&B[0]
            assert 0 in good[mid]
            for i in range(mid-1,-1,-1):
                good[i]={p for p in P[i] if any(p+w in good[i+1] for c,w,e in groups[i])}
                check()
            for j,g in enumerate(right):
                i=mid+j
                good[i+1]={p+w for p in good[i] for c,w,e in g if p+w in B[j+1]}
                check()
            assert good[0]==good[-1]=={0}
            sums=[];ids=[];offset=0
            for layer in good:
                a=sorted(layer);sums.append(a)
                ids.append({p:offset+i for i,p in enumerate(a)})
                offset+=len(a)
            if offset>2000000:raise Budget("single-pole state budget")
            transitions=[]
            paths=[0]*offset;paths[ids[0][0]]=1
            for i,g in enumerate(groups):
                for p,u in ids[i].items():
                    assert paths[u]>0
                    for code,w,e in g:
                        v=ids[i+1].get(p+w)
                        if v is not None:
                            transitions.append((u,code,v))
                            paths[v]+=paths[u]
                    if len(transitions)>2000000:raise Budget("single-pole transition budget")
                check()
            return dict(groups=groups,lcm=str(L),state_sums=[[str(x) for x in a] for a in sums],transitions=transitions,start=ids[0][0],final=ids[-1][0],states=offset,neutral_rows=paths[ids[-1][0]],half_products=[lp,rp],prefix_sizes=list(map(len,P)),suffix_sizes=list(map(len,B)))
        def walk(diagram,row):
            remaining=set(row)
            steps={(u,c):v for u,c,v in diagram["transitions"]}
            assert len(steps)==len(diagram["transitions"])
            u=diagram["start"]
            for g in diagram["groups"]:
                choices=[(code,e) for code,w,e in g if e is not None and e in remaining]
                if len(choices)>1:return False
                code,e=choices[0] if choices else (0,None)
                if e is not None:remaining.remove(e)
                if (u,code) not in steps:return False
                u=steps[u,code]
            return not remaining and u==diagram["final"]
        # Exhaustive independent Fraction controls, including the empty row,
        # all signed span assignments and opposite-orientation rejections.
        controls={"catalogues":0,"signed_assignments":0,"accepted_rows":0}
        for S in range(3,14):
            es=[(a,S-a) for a in range(S+1) if a!=S-a and (a+2*(S-a))%5!=0]
            if len(es)>13:continue
            d=make_mdd(es)
            accepted=0
            for bits in range(1<<len(es)):
                row=[e for i,e in enumerate(es) if bits>>i&1]
                want=len({abs(b-a) for a,b in row})==len(row) and sum(fractions.Fraction(1,b-a) for a,b in row)==0
                got=walk(d,row)
                assert got==want
                accepted+=got
                controls["signed_assignments"]+=1
            assert accepted==d["neutral_rows"]
            controls["accepted_rows"]+=accepted
            controls["catalogues"]+=1
        write(out/"controls.json",controls)
        renew_if_due()
        dest=out/"unfixed-C96-core5-exact-mdd"
        info=dict(C=96,shift=20,sink=30,core_id=5,mask=0,solver=solver_tag,source_sha256=sha(pathlib.Path(__file__).read_bytes()),exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,full_problem_solved=False,independent_external_review=False,prior_diagnostic_model_sha256=prev44["model_sha256"])
        t0=monotonic();stage="geometry"
        try:
            comp,nc,starts,ends,outs,ins=phys.free_chains(96,20,30,5)
            rt,rh=sorted(outs),sorted(ins)
            assert len(rt)==len(rh)==77 and nc==82
            assert len({comp[a] for a in rt})==len(rt) and len({comp[b] for b in rh})==len(rh)
            raw_arcs=sorted((a,b) for a in rt for b in rh if a!=b and comp[a]!=comp[b])
            assert len(raw_arcs)==5856
            desc=json.loads(stem96.with_suffix(".model.json").read_text())
            restored={tuple(k) if type(k) is list else k:v for k,v in desc["components"]}
            assert desc["fixed"]==[] and restored==comp and desc["starts"]==starts and desc["ends"]==ends
            assert desc["residual_tails"]==rt and desc["residual_heads"]==rh
            stage="independent_pruning_replay"
            proof=json.loads(stem96.with_suffix(".pruning.json").read_text())
            groups=collections.defaultdict(set)
            for e in raw_arcs:groups[sum(e)].add(e)
            span_checks=modular_checks=0
            for rec in proof["eliminations"]:
                S,d,p=rec["S"],rec["span"],rec["prime"]
                es=groups[S];spans={abs(b-a) for a,b in es}
                assert spans==set(rec["remaining"]) and d in spans
                assert p>=2 and all(p%j for j in range(2,math.isqrt(p)+1))
                L=math.lcm(*spans)
                assert (L//d)%p!=0 and all((L//e)%p==0 for e in spans-{d})
                groups[S]={e for e in es if abs(e[1]-e[0])!=d}
                span_checks+=1
                if span_checks%100==0:renew_if_due()
            for rec in proof["modular_eliminations"]:
                S,m=rec["S"],rec["modulus"];es=groups[S]
                L=math.lcm(*(abs(b-a) for a,b in es))
                assert len(es)==rec["domain_size"] and L==int(rec["lcm"]) and m>=2 and L%m==0
                byspan=collections.defaultdict(set)
                for a,b in es:byspan[abs(b-a)].add((L//(b-a))%m)
                removed={tuple(e) for e in rec["removed"]}
                assert removed and removed<=es
                for a,b in sorted(removed):
                    # Direct finite set sums, not the prior rotation/bitset code.
                    possible={0};d=abs(b-a)
                    for k,rs in sorted(byspan.items()):
                        if k!=d:possible={(x+y)%m for x in possible for y in rs|{0}}
                    assert (-(L//(b-a)))%m not in possible
                    modular_checks+=1
                groups[S]=es-removed
                renew_if_due()
            arcs=sorted(e for es in groups.values() for e in es)
            assert arcs==[tuple(e) for e in desc["arcs"]]
            assert len(arcs)==2229 and span_checks==1449 and modular_checks==1421
            audit=dict(raw_arcs=len(raw_arcs),retained_arcs=len(arcs),span_checks=span_checks,modular_orientation_checks=modular_checks,prior_pruning_sha256=prev44["pruning_sha256"],model_description_sha256=prev44["model_description_sha256"],component_map_checked=True)
            write(out/"pruning-replay.json",audit);info.update(audit)
            stage="exact_mdd_construction"
            # Preserve the reviewed physical-circuit closure family from the
            # exact C96 source. Replace only the pole arithmetic encoding.
            cp,engine_hashes=phys.load_engine()
            assert engine_hashes==engine_preflight
            model=cp.CpModel()
            vs=[model.new_bool_var(f"hh_{a}_{b}") for a,b in arcs]
            lookup={e:i for i,e in enumerate(arcs)}
            dout=collections.defaultdict(list);din=collections.defaultdict(list)
            for (a,b),v in zip(arcs,vs):dout[a].append(v);din[b].append(v)
            for a in rt:model.add_exactly_one(dout[a])
            for b in rh:model.add_exactly_one(din[b])
            prior=json.loads(stem96.with_suffix(".row-channels.json").read_text())
            old_by={entry["S"]:entry for entry in prior}
            assert len(old_by)==prev44["channel_poles"]
            prior_checked=0;stats=[];total_states=total_transitions=total_rows=0;direct_poles=0
            graph=out/"exact-mdd.jsonl";deadline=monotonic()+300
            with graph.open("w") as f:
                for S,es in sorted(groups.items()):
                    if not es:continue
                    d=make_mdd(es,renew_if_due,deadline)
                    assert d["neutral_rows"]>=1
                    if S in prev_counts:assert d["neutral_rows"]==prev_counts[S], ("previous exact row count mismatch",S)
                    if S in old_by:
                        entry=old_by[S];inds=set(entry["indices"])
                        assert all(sum(arcs[i])==S for i in inds)
                        for rr in entry["rows"]:
                            assert set(rr)<=inds
                            row=[arcs[i] for i in rr]
                            assert sum(fractions.Fraction(1,b-a) for a,b in row)==0 and walk(d,row)
                            prior_checked+=1
                    total_states+=d["states"];total_transitions+=len(d["transitions"]);total_rows+=d["neutral_rows"]
                    if total_states>2000000 or total_transitions>2000000:raise Budget("global MDD model size budget")
                    labels=[]
                    linear=[]
                    for j,g in enumerate(d["groups"]):
                        lits=[vs[lookup[e]] for c,w,e in g if e is not None]
                        codes=[c for c,w,e in g]
                        label=model.new_int_var_from_domain(cp.Domain.from_values(codes),f"pole_{S}_span_{j}")
                        model.add_at_most_one(lits)
                        model.add(label==sum(c*vs[lookup[e]] for c,w,e in g if e is not None))
                        labels.append(label)
                        linear.extend((w,vs[lookup[e]]) for c,w,e in g if e is not None)
                    model.add_automaton(labels,d["start"],[d["final"]],d["transitions"])
                    # Redundant exact integer equation when the sum of absolute
                    # coefficient bounds is safe in CP-SAT's int64 arithmetic.
                    if sum(abs(w) for w,v in linear)<2**60:
                        model.add(sum(w*v for w,v in linear)==0)
                        direct_poles+=1
                    f.write(json.dumps(dict(S=S,**d),separators=(",",":"))+"\n");f.flush()
                    stats.append(dict(S=S,arcs=len(es),states=d["states"],transitions=len(d["transitions"]),neutral_rows=d["neutral_rows"],half_products=d["half_products"]))
                    write(out/"per-pole-progress.json",stats)
                    renew_if_due()
            assert prior_checked==prev44["channel_rows"]
            assert set(prev_counts)<= {x["S"] for x in stats}
            assert len(stats)==prev44["channel_poles"]+prev44["fallback_poles"]
            # A virtual spanning circuit exists exactly for a physical forest
            # covering the five source-to-exit paths. Keep the reviewed closure
            # symmetry cuts without fixing any archived physical routing.
            circuit=[(comp[a],comp[b],v) for (a,b),v in zip(arcs,vs)]
            closure=[]
            for a in ends:
                for b in starts:
                    if a!=b:
                        v=model.new_bool_var(f"close{a}_{b}")
                        circuit.append((a,b,v));closure.append((a,b,v))
            for a in ends:model.add_exactly_one([v for u,b,v in closure if u==a])
            for b in starts:model.add_exactly_one([v for a,u,v in closure if u==b])
            missing=set(range(nc))-{q for a,b,v in circuit for q in (a,b)}
            if missing:
                off=model.new_bool_var("off");model.add(off==0)
                for q in sorted(missing):circuit.append((q,(q+1)%nc,off))
            model.add_circuit(circuit)
            admissible=desc["closure_family"]
            assert admissible and all(sorted(V)==list(range(5)) and all(ends[j]!=starts[V[j]] for j in range(5)) for V in admissible)
            selectors=[model.new_bool_var(f"universal_closure{j}") for j in range(len(admissible))]
            model.add_exactly_one(selectors)
            for a,b,v in closure:
                model.add(v==sum(sel for V,sel in zip(admissible,selectors) if starts[V[ends.index(a)]]==b))
            renew_if_due()
            info.update(mdd_states=total_states,mdd_transitions=total_transitions,exact_neutral_rows_including_empty=total_rows,exact_nonempty_rows=total_rows-len(stats),poles=len(stats),prior_channel_rows_checked=prior_checked,prior_exact_pole_counts_checked=len(prev_counts),direct_integer_poles=direct_poles,closure_family_size=len(admissible),automata_sha256=sha(graph.read_bytes()),engine_sha256=engine_hashes)
            stage="model_validation"
            assert not model.validate(),model.validate()
            pb=dest.with_suffix(".pb")
            assert model.export_to_file(str(pb))
            info.update(model_sha256=sha(pb.read_bytes()),model_variables=len(model.proto.variables),model_constraints=len(model.proto.constraints))
            assert info["model_sha256"] not in prior_model_hashes
            write(dest.with_suffix(".model.json"),dict(C=96,arcs=arcs,per_pole=stats,components=desc["components"],starts=starts,ends=ends,closure_family=admissible,automata_sha256=info["automata_sha256"],model_sha256=info["model_sha256"]))
            info["new_model_description_sha256"]=sha(dest.with_suffix(".model.json").read_bytes())
            stage="candidate_solver"
            renew_if_due()
            solver=cp.CpSolver()
            solver.parameters.max_time_in_seconds=240
            solver.parameters.num_search_workers=4
            solver.parameters.random_seed=316208+96*10+5
            status=solver.solve(model)
            assert status!=cp.MODEL_INVALID,solver.solution_info()
            info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,branches=solver.num_branches,conflicts=solver.num_conflicts,solver_response=solver.response_stats())
            renew_if_due()
            if status in (cp.OPTIMAL,cp.FEASIBLE):
                stage="independent_exact_positive_replay"
                selected=[e for e,v in zip(arcs,vs) if solver.value(v)]
                selected_closure=[(a,b) for a,b,v in closure if solver.value(v)]
                assert collections.Counter(a for a,b in selected)==collections.Counter(rt)
                assert collections.Counter(b for a,b in selected)==collections.Counter(rh)
                assert extend({},[(comp[a],comp[b]) for a,b in selected]) is not None
                poles=collections.defaultdict(list)
                for a,b in selected:poles[a+b].append(fractions.Fraction(1,b-a))
                assert all(sum(v)==0 for v in poles.values())
                assert len(selected_closure)==5 and {a for a,b in selected_closure}==set(ends) and {b for a,b in selected_closure}==set(starts)
                write(dest.with_suffix(".selected.json"),dict(selected=selected,closure=selected_closure))
                phys.save_incumbent(info,dest,selected)
                if info["cap_full_replay"]:
                    stage="export"
                    q=subprocess.run([sys.executable,str(root/"cap-prefix-review/export_mixed_q.py"),str(dest.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],cwd=root,env=env,capture_output=True,text=True,timeout=50)
                    (out/"export.stdout").write_text(q.stdout);(out/"export.stderr").write_text(q.stderr)
                    info["export_exit"]=q.returncode
        except Budget as err:
            info.update(status="BUDGET",failure_stage=stage,error=str(err))
        except Exception as err:
            info.update(status="ERROR",failure_stage=stage,error=type(err).__name__+": "+str(err))
            dest.with_suffix(".exception.txt").write_text(traceback.format_exc())
        info["seconds"]=monotonic()-t0
        write(dest.with_suffix(".receipt.json"),info)
        write(out/"results.json",[info])
        print("RESULT="+json.dumps(info),flush=True)
        state["latest_exact_mdd_C96_results"]="cap-search/successor-20261212-c96-mdd-54/results.json"
        state["upper_cap_found"]=info["exact_upper_verified"]
        state["next"]=("Verify actual exported proof with current stock official checker and independent same-bytes review." if info["cap_full_replay"] else "Find all48 compatible lower witnesses and Q orbit checks for the exact upper cap." if info["exact_upper_verified"] else "Review C96 exact MDD counts, source and candidate solver outcome. If no candidate, use the stored graph for independent replay or a distinct exact construction; solver diagnostic status or budget is no exclusion.")
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# C96 exact split-prefix/suffix integer decision diagrams\n\nAll 216 candidate receipts and result files are reconciled from frozen Git bytes. Generation 53 stopped before constructing any actual pole diagram because OR-Tools was missing. The pinned engine and two-sided automaton smoke test are checked before ownership acquisition and recorded in dependency-preflight.json. The previous C96 full-row MITM hit the single-pole row budget. This distinct model represents all neutral subsets by layered states storing the exact cumulative signed numerator, with one span choice per layer and final numerator zero. Prefix and suffix reachability are computed separately, intersected at the midpoint, and propagated both ways; path counts are exact arbitrary-precision integers, not materialized rows. Every accepted path is neutral by summing its transition weights, and every neutral choice sequence survives all cuts by its actual prefix and complementary suffix. The complete graph is source-bound and archived. The previous completed per-pole counts and every archived channel row are rechecked. Direct exact integer equations are retained when safely representable, and the reviewed universal physical-circuit closures are retained. The size/time budgets are 2,000,000 MDD states/transitions and 300 seconds to build, with a 240-second CP-SAT candidate search. Diagnostic INFEASIBLE, UNKNOWN, budget or error does not establish a formal exclusion. Any positive cap requires the independent rational and physical checker, 48 actual full permutations, Q orbit checks, stock official checker and independent review. No external review is asserted.\n\n"+json.dumps(dict(controls=controls,result=info),indent=2)+"\n\nNext: "+state["next"]+"\n"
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
        git(research,"commit","-q","-m","Run C96 signed-span decision diagrams after pinned solver dependency preflight")
        c=git(research,"rev-parse","HEAD").stdout.strip()
        assert git(research,"rev-parse","HEAD^").stdout.strip()==BASE
        git(research,"push","origin","HEAD:refs/heads/"+BRANCH)
        assert head(BRANCH)==c
        git(research,"fetch","--no-tags","--depth=1","origin","refs/heads/"+BRANCH)
        assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==c
        for rel,h in manifest.items():
            assert git(research,"rev-parse",c+":"+rel).stdout.strip()==blob((research/rel).read_bytes()) and sha((research/rel).read_bytes())==h
        for rel,entry in packed.items():
            z=b"".join(subprocess.check_output(["git","show",c+":"+q],cwd=research,env=gitenv) for q in entry["parts"])
            assert sha(z)==entry["gzip_sha256"] and sha(gzip.decompress(z))==entry["sha256"]
        p=str((out/"REPORT.md").relative_to(research));got,_=read(p,c);assert got==(out/"REPORT.md").read_bytes()
        checkpoint={"commit":c,"path":p};print("CHECKPOINT="+json.dumps(checkpoint),flush=True)
    finally:
        if generation is not None:print("RELEASE="+json.dumps(transition("release",checkpoint),sort_keys=True),flush=True)
