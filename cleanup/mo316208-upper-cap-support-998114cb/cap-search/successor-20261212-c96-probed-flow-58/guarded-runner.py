"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="3f802b731febd4f3fa074ffad07251328ff60d15"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
# Reviewed one-commit fast-forward of W09: only MO503885 acceptance/publication
# audit fields changed in STATE.json; the MO316208 checkpoint and all proof inputs
# remain pinned at PARENT. Keep the exact current branch fence independent.
W09_HEAD="29e09a853d2525b3fd034023e294cbe5d5860701"
OLD_CHECKPOINT={"commit":BASE,"path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261212-c96-flow-rank-57/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261212-c96-probed-flow-58"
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
        if not any(w["id"]==48924068845 and w["head_sha"]=="1764f4eae59ef2bd29ebdfd4af231b59ff3ed0c0" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 54 terminal receipt missing")
        if not any(w["id"]==48930030916 and w["head_sha"]=="a8da5f688af63b346afed84cf4b3b20cfd38887d" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 55 terminal receipt missing")
        if not any(w["id"]==48946840049 and w["head_sha"]=="48b798bfb2d6f26e8777cf9e0197d26a96041ae4" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 56 terminal receipt missing")
        if not any(w["id"]==48951262188 and w["head_sha"]=="f4904e3c69e1a76e46ab6936b7dc713a50c5b276" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 57 terminal receipt missing")
        runs=api("actions/runs?branch="+urllib.parse.quote(known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in runs) or not any(w["id"]==47513069389 and w["head_sha"]=="4c7526068458e96c35fbaf01b305277047e1f297" and w["conclusion"]=="success" for w in runs):raise RuntimeError("Retired parent host terminal evidence changed")
    record=ops["tasks"][KEY]
    if claim:
        if live(record,now) or record["expires_at"] is not None or record["generation"]!=57 or record["run_id"]!="mo316208-cap-auto-20261212-c96-flow-rank-57" or record["checkpoint"]!=OLD_CHECKPOINT:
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
    # Reconcile generation 53/54 and all actual historical candidate bytes.
    latest53=root/"cap-search"/"successor-20261212-c96-mdd-53"
    latest54=root/"cap-search"/"successor-20261212-c96-mdd-54"
    for previous in (latest53,latest54):
        for rel,h in json.loads((previous/"MANIFEST.json").read_text()).items():
            raw=(research/rel).read_bytes()
            assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
        for rel,h in json.loads((previous/"frozen-inputs.json").read_text()).items():
            assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    old53=json.loads((latest53/"results.json").read_text())
    assert len(old53)==1 and old53[0]==json.loads((latest53/"unfixed-C96-core5-exact-mdd.receipt.json").read_text())
    assert old53[0]["status"]=="ERROR" and old53[0]["error"]=="ModuleNotFoundError: No module named 'ortools'"
    last54=json.loads((latest54/"results.json").read_text())
    assert len(last54)==1
    prev54=last54[0]
    assert prev54==json.loads((latest54/"unfixed-C96-core5-exact-mdd.receipt.json").read_text())
    assert (prev54["C"],prev54["shift"],prev54["sink"],prev54["core_id"],prev54["mask"],prev54["status"])==(96,20,30,5,0,"UNKNOWN")
    assert not prev54["exact_upper_verified"] and not prev54["cap_full_replay"] and not prev54["formal_exclusion"]
    assert sha((latest54/"guarded-runner.py").read_bytes())==prev54["source_sha256"]
    graph=latest54/"exact-mdd.jsonl"
    modelpath=latest54/"unfixed-C96-core5-exact-mdd.model.json"
    assert sha(graph.read_bytes())==prev54["automata_sha256"]=="79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b"
    assert sha(modelpath.read_bytes())==prev54["new_model_description_sha256"]
    assert sha((latest54/"unfixed-C96-core5-exact-mdd.pb").read_bytes())==prev54["model_sha256"]
    latest55=root/"cap-search"/"successor-20261212-c96-mdd-gac-55"
    for rel,h in json.loads((latest55/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest55/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last55=json.loads((latest55/"results.json").read_text())
    assert len(last55)==1
    prev55=last55[0]
    assert prev55==json.loads((latest55/"unfixed-C96-core5-mdd-gac.receipt.json").read_text())
    assert (prev55["C"],prev55["shift"],prev55["sink"],prev55["core_id"],prev55["mask"],prev55["status"],prev55["best_partial_edges"])==(96,20,30,5,0,"BUDGET",35)
    assert not prev55["exact_upper_verified"] and not prev55["cap_full_replay"] and not prev55["formal_exclusion"]
    assert sha((latest55/"guarded-runner.py").read_bytes())==prev55["source_sha256"]
    assert prev55["graph_sha256"]==prev54["automata_sha256"]
    # The preceding full Boolean-model attempt was UNKNOWN, never an exclusion.
    latest56=root/"cap-search"/"successor-20261212-c96-boolean-rank-56"
    for rel,h in json.loads((latest56/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest56/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last56=json.loads((latest56/"results.json").read_text())
    assert len(last56)==1
    prev56=last56[0]
    assert prev56==json.loads((latest56/"unfixed-C96-core5-boolean-rank.receipt.json").read_text())
    assert (prev56["C"],prev56["shift"],prev56["sink"],prev56["core_id"],prev56["mask"],prev56["status"])==(96,20,30,5,0,"UNKNOWN")
    assert not prev56["exact_upper_verified"] and not prev56["cap_full_replay"] and not prev56["formal_exclusion"]
    assert sha((latest56/"guarded-runner.py").read_bytes())==prev56["source_sha256"]=="d1c32de0895a3a4419bf950f769af5a0407fef62ec8180ca4080174824bde160"
    assert sha((latest56/"unfixed-C96-core5-boolean-rank.pb").read_bytes())==prev56["model_proto_sha256"]
    assert prev56["graph_sha256"]==prev54["automata_sha256"]
    latest57=root/"cap-search"/"successor-20261212-c96-flow-rank-57"
    for rel,h in json.loads((latest57/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest57/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last57=json.loads((latest57/"results.json").read_text())
    assert len(last57)==1
    prev57=last57[0]
    assert prev57==json.loads((latest57/"unfixed-C96-core5-flow-rank.receipt.json").read_text())
    assert (prev57["C"],prev57["shift"],prev57["sink"],prev57["core_id"],prev57["mask"],prev57["status"])==(96,20,30,5,0,"UNKNOWN")
    assert not prev57["exact_upper_verified"] and not prev57["cap_full_replay"] and not prev57["formal_exclusion"]
    assert sha((latest57/"guarded-runner.py").read_bytes())==prev57["source_sha256"]
    assert sha((latest57/"unfixed-C96-core5-flow-rank.pb").read_bytes())==prev57["model_proto_sha256"]
    assert prev57["graph_sha256"]==prev54["automata_sha256"]
    solver_tag="C96 full MDD unit-flow plus exact failed-literal and conditional Hall/forest propagation clauses"
    actual_receipts=0
    for rel,hsh in deps.items():
        p=research/rel
        if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
            raw=p.read_bytes()
            assert sha(raw)==hsh
            actual_receipts+=1
            for rec in objects(json.loads(raw)):
                assert rec.get("solver")!=solver_tag,("unchanged historical solver overlap",rel)
                assert not rec.get("exact_upper_verified",False) and not rec.get("cap_full_replay",False)
    assert actual_receipts==224,("Receipt census changed",actual_receipts)
    print("ACTUAL_RECEIPTS_RECONCILED="+str(actual_receipts),flush=True)
    import collections, fractions, itertools, math, random, functools, platform
    sys.path.insert(0,str(root/"cap-search"))
    import any_circuit_search as phys
    # All actual receipts were read before installing the pinned solver and claiming.
    oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),True)
    assert phys.ORTOOLS_VERSION=="9.15.6755"
    subprocess.run([sys.executable,"-m","pip","install","--disable-pip-version-check","ortools=="+phys.ORTOOLS_VERSION],env=env,check=True,timeout=180)
    cp,engine=phys.load_engine()
    old_engine=json.loads((latest54/"dependency-preflight.json").read_text())["engine_sha256"]
    assert engine==old_engine,("Pinned engine bytes changed",engine)
    def encode_language(model,x,d):
        # Unit integral flow on the exact layered DAG. Conservation and a
        # unique source/sink force exactly one complete source-to-sink path.
        # For each nonempty label, its arc variable equals the sum of all
        # transitions carrying that label in this layer. Empty is implicit.
        # The isolated pole LP relaxation is the convex hull of path labels
        # (flow decomposition). Coupling across physical degrees is linear.
        n=d["n"]
        incoming=[[] for _ in range(n)];outgoing=[[] for _ in range(n)]
        layer={0};seen={0};used=set()
        for k,(g,es) in enumerate(zip(d["groups"],d["edges"])):
            labs={1<<c:j for c,j in g}
            assert len(labs)==len(g) and {u for u,bit,v in es}==layer
            nxt={v for u,bit,v in es}
            assert nxt and not (seen&nxt)
            by_label={bit:[] for bit in labs}
            for u,bit,v in es:
                assert bit in labs
                z=model.new_bool_var("flow_%s_%d_%d_%d"%(d["S"],u,bit,v))
                outgoing[u].append(z);incoming[v].append(z);by_label[bit].append(z)
            for bit,j in labs.items():
                if j>=0:
                    i=d["ids"][j]
                    assert i not in used;used.add(i)
                    model.add(sum(by_label[bit])==x[i])
            # Redundant layer equation makes the unit-flow bound explicit.
            model.add(sum(z for bit in labs for z in by_label[bit])==1)
            seen.update(nxt);layer=nxt
        assert layer=={n-1} and seen==set(range(n)) and used==set(d["ids"])
        for v in range(n):
            model.add(sum(outgoing[v])-sum(incoming[v])==(1 if v==0 else -1 if v==n-1 else 0))
    def rank_forest(model,nc,starts,edges):
        # Root-zero positions with explicit tight linear implications.
        # For x=1 the two inequalities force r[b]=r[a]+1. For x=0
        # each is automatic for ranks in 0..nc-1. A cycle is impossible
        # by summation, and all forests admit the true path positions.
        rank=[model.new_int_var(0,nc-1,"rank_%d"%a) for a in range(nc)]
        for a in starts:model.add(rank[a]==0)
        for a,b,x in edges:
            assert 0<=a<nc and 0<=b<nc
            model.add(rank[b]-rank[a]>=1-nc*(1-x))
            model.add(rank[b]-rank[a]<=1+max(0,nc-2)*(1-x))
            # Exact reified equation is redundant and improves propagation.
            model.add(rank[b]==rank[a]+1).only_enforce_if(x)
        return rank
    # Acceptance/rejection controls for the actual clause encoders, including
    # closed cycles and open paths.
    smoke={}
    def check_smoke(model,expected,name):
        assert not model.validate(),model.validate()
        sol=cp.CpSolver();sol.parameters.max_time_in_seconds=5;sol.parameters.num_search_workers=1
        got=sol.solve(model);assert got==expected,(name,sol.status_name(got))
        smoke[name]=sol.status_name(got)
    for a,b in itertools.product((0,1),repeat=2):
        model=cp.CpModel();xx=[model.new_bool_var("x"),model.new_bool_var("y")]
        encode_language(model,xx,dict(S=0,n=4,ids=(0,1),groups=[((0,-1),(1,0)),((0,-1),(1,1))],edges=[[(0,1,1),(0,2,2)],[(1,1,3),(2,2,3)]]))
        for x,v in zip(xx,(a,b)):model.add_bool_or([x if v else ~x])
        check_smoke(model,cp.OPTIMAL if a==b else cp.INFEASIBLE,"two_label_%d%d"%(a,b))
    for n,cycle in [(2,False),(2,True),(4,False),(4,True),(5,True)]:
        model=cp.CpModel();ee=[(i,i+1) for i in range(n-1)]+([(n-1,0)] if cycle else [])
        evars=[model.new_bool_var("edge_%d"%i) for i in range(len(ee))]
        rank_forest(model,n,[] if cycle else [0],[(a,b,x) for (a,b),x in zip(ee,evars)])
        for x in evars:model.add_bool_or([x])
        check_smoke(model,cp.INFEASIBLE if cycle else cp.OPTIMAL,"rank_%d_%s"%(n,cycle))
    dependency_preflight=dict(version=phys.ORTOOLS_VERSION,engine_sha256=engine,boolean_clause_smoke=smoke,actual_receipts=actual_receipts,predecessor_checkpoint=BASE)
    print("DEPENDENCY_PREFLIGHT="+json.dumps(dependency_preflight,sort_keys=True),flush=True)
    assert phys.load_engine()[1]==engine
    oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),True)
    generation=None;checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261212-c96-probed-flow-58"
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
        class Budget(Exception):pass
        dest=out/"unfixed-C96-core5-probed-flow"
        info=dict(C=96,shift=20,sink=30,core_id=5,mask=0,solver=solver_tag,source_sha256=sha(pathlib.Path(__file__).read_bytes()),exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,full_problem_solved=False,independent_external_review=False,graph_sha256=prev54["automata_sha256"],model_description_sha256=prev54["new_model_description_sha256"],predecessor_model_sha256=prev57["model_proto_sha256"])
        t0=monotonic();stage="independent_exact_graph_replay"
        try:
            desc=json.loads(modelpath.read_text())
            arcs=[tuple(e) for e in desc["arcs"]]
            assert len(arcs)==len(set(arcs))==2229 and arcs==sorted(arcs)
            ix={e:i for i,e in enumerate(arcs)}
            comp,nc,starts,ends,outs,ins=phys.free_chains(96,20,30,5)
            restored={tuple(k) if isinstance(k,list) else k:v for k,v in desc["components"]}
            assert nc==82 and len(outs)==len(ins)==77 and restored==comp and starts==desc["starts"] and ends==desc["ends"]
            assert all(a in outs and b in ins and a!=b and comp[a]!=comp[b] for a,b in arcs)
            assert arcs==[tuple(e) for e in json.loads(stem96.with_suffix(".model.json").read_text())["arcs"]]
            # Independent weighted convolution computes exact row counts from
            # signed rational spans, not the archived reachability tables.
            def convolution(groups):
                v={0:1}
                for group in groups:
                    w=collections.defaultdict(int)
                    for x,n in v.items():
                        for c,weight,i in group:w[x+weight]+=n
                    v=w
                    renew_if_due()
                return v
            diagrams=[];seen=set();stats=[];arc_pole={}
            for line in graph.read_text().splitlines():
                d=json.loads(line);S=d["S"];L=int(d["lcm"])
                gs=[];spans=set()
                for g in d["groups"]:
                    group=[];localspans=set()
                    for c,w,e in g:
                        if e is None:
                            assert (c,w)==(0,0);group.append((c,w,-1))
                        else:
                            a,b=e;i=ix[a,b]
                            assert i not in seen and a+b==S and c==(1 if b>a else 2)
                            assert L%abs(b-a)==0 and w==L//(b-a)
                            seen.add(i);arc_pole[i]=len(diagrams);localspans.add(abs(b-a))
                            group.append((c,w,i))
                    assert len(localspans)==1 and not (localspans&spans)
                    spans|=localspans
                    assert group[0]==(0,0,-1) and len({c for c,w,i in group})==len(group)
                    gs.append(group)
                assert L==math.lcm(*spans)
                layers=[[int(v) for v in ls] for ls in d["state_sums"]]
                assert len(layers)==len(gs)+1 and layers[0]==layers[-1]==[0]
                assert all(ls==sorted(set(ls)) for ls in layers)
                off=[];n=0
                for ls in layers:off.append(n);n+=len(ls)
                assert n==d["states"] and d["start"]==0 and d["final"]==n-1
                paths=[0]*n;paths[0]=1;expected=[];edges=[]
                for j,g in enumerate(gs):
                    targets={s:off[j+1]+k for k,s in enumerate(layers[j+1])}
                    edge=[]
                    for k,s in enumerate(layers[j]):
                        u=off[j]+k
                        assert paths[u]>0
                        for c,w,i in g:
                            v=targets.get(s+w)
                            if v is not None:
                                expected.append([u,c,v]);edge.append((u,1<<c,v))
                                paths[v]+=paths[u]
                    edges.append(edge)
                assert expected==d["transitions"] and paths[-1]==d["neutral_rows"]
                back=bytearray(n);back[-1]=1
                for u,c,v in reversed(expected):
                    if back[v]:back[u]=1
                assert all(back)
                split=0;product=1
                while product<d["half_products"][0]:
                    product*=len(gs[split]);split+=1
                assert product==d["half_products"][0] and math.prod(map(len,gs[split:]))==d["half_products"][1]
                left=convolution(gs[:split]);right=convolution(gs[split:])
                independent=sum(v*right.get(-k,0) for k,v in left.items())
                assert independent==paths[-1]
                ids=tuple(i for g in gs for c,w,i in g if i>=0)
                local={i:j for j,i in enumerate(ids)}
                groups=[tuple((c,local[i] if i>=0 else -1) for c,w,i in g) for g in gs]
                diagrams.append(dict(S=S,n=n,ids=ids,groups=groups,edges=edges,rows=independent))
                stats.append(dict(S=S,arcs=len(ids),states=n,transitions=len(expected),neutral_rows=independent))
                renew_if_due()
            assert seen==set(range(len(arcs))) and len(diagrams)==161
            totals=dict(poles=len(diagrams),arcs=len(seen),states=sum(x["states"] for x in stats),transitions=sum(x["transitions"] for x in stats),neutral_rows_including_empty=sum(x["neutral_rows"] for x in stats))
            assert totals==dict(poles=161,arcs=2229,states=129117,transitions=195979,neutral_rows_including_empty=1066919)
            write(out/"independent-graph-replay.json",dict(totals=totals,per_pole=stats,graph_sha256=info["graph_sha256"],model_description_sha256=info["model_description_sha256"]))
            info["graph_replay"]=totals
            stage="conditional_exact_propagation"
            def supports(d,key):
                groups=d["groups"];edges=d["edges"];n=d["n"]
                masks=[]
                for g in groups:
                    chosen=[c for c,j in g if j>=0 and key[j]==2]
                    if len(chosen)>1:return None
                    masks.append((1<<chosen[0]) if chosen else sum(1<<c for c,j in g if j<0 or key[j]&2))
                fw=bytearray(n);fw[0]=1
                for mask,es in zip(masks,edges):
                    for u,bit,v in es:
                        if fw[u] and mask&bit:fw[v]=1
                if not fw[-1]:return None
                bw=bytearray(n);bw[-1]=1;allowed=[0]*len(groups)
                for k in range(len(groups)-1,-1,-1):
                    mask=masks[k];es=edges[k];ok=0
                    for u,bit,v in es:
                        if bw[v] and mask&bit:
                            bw[u]=1
                            if fw[u]:ok|=bit
                    assert ok
                    allowed[k]=ok
                result=list(key)
                for g,ok in zip(groups,allowed):
                    for c,j in g:
                        if j>=0:
                            bit=1<<c
                            result[j]&=(2 if ok&bit else 0)|(1 if ok&~bit else 0)
                            if not result[j]:return None
                return bytes(result)
            # Matching support: given a perfect matching, an unused edge
            # belongs to another perfect matching iff it lies on a directed
            # alternating cycle after contracting matched pairs.
            def hall_support(adj):
                n=len(adj);mt=[-1]*n
                def augment(i,seen):
                    for j in adj[i]:
                        if j in seen:continue
                        seen.add(j)
                        if mt[j]<0 or augment(mt[j],seen):
                            mt[j]=i;return True
                    return False
                for i in sorted(range(n),key=lambda i:(len(adj[i]),i)):
                    if not augment(i,set()):return None
                assert sorted(mt)==list(range(n))
                reach=[(1<<i)|sum(1<<k for k in {mt[j] for j in adj[i] if mt[j]!=i}) for i in range(n)]
                for k in range(n):
                    bit=1<<k;r=reach[k]
                    for i in range(n):
                        if reach[i]&bit:reach[i]|=r
                return [{j for j in row if reach[mt[j]]&(1<<i)} for i,row in enumerate(adj)]
            rng=random.Random(316208)
            controls=dict(hall_graphs=0,pole_masks=0)
            for n in range(1,6):
                for trial in range(80):
                    adj=[[j for j in range(n) if rng.randrange(3)] for i in range(n)]
                    sols=[p for p in itertools.permutations(range(n)) if all(p[i] in adj[i] for i in range(n))]
                    wanted=[{p[i] for p in sols} for i in range(n)] if sols else None
                    assert hall_support(adj)==wanted
                    controls["hall_graphs"]+=1
            for d in diagrams:
                if len(d["ids"])>10:continue
                candidates=[]
                for mask in range(1<<len(d["ids"])):
                    chosen=[arcs[i] for j,i in enumerate(d["ids"]) if mask>>j&1]
                    if len({abs(b-a) for a,b in chosen})==len(chosen) and sum(fractions.Fraction(1,b-a) for a,b in chosen)==0:
                        candidates.append(mask)
                assert len(candidates)==d["rows"]
                for trial in range(12):
                    key=bytes(rng.randrange(1,4) for _ in d["ids"])
                    valid=[m for m in candidates if all(k&(2 if m>>j&1 else 1) for j,k in enumerate(key))]
                    want=bytes((1 if any(not(m>>j&1) for m in valid) else 0)|(2 if any(m>>j&1 for m in valid) else 0) for j in range(len(key))) if valid else None
                    assert supports(d,key)==want
                    controls["pole_masks"]+=1
            write(out/"controls.json",controls)
            info["controls"]=controls
            # Per-pole cache is bounded and keyed by the entire local domain.
            # Only constraints incident to a changed variable enter the queue.
            cache=[]
            for d in diagrams:
                def make_cache(d):
                    @functools.lru_cache(maxsize=128)
                    def cached(key):return supports(d,key)
                    return cached
                cache.append(make_cache(d))
            tails=sorted(outs);heads=sorted(ins)
            ti={a:i for i,a in enumerate(tails)};hi={b:i for i,b in enumerate(heads)}
            outgroups=[[] for _ in tails];ingroups=[[] for _ in heads]
            for i,(a,b) in enumerate(arcs):
                outgroups[ti[a]].append(i);ingroups[hi[b]].append(i)
            degree=outgroups+ingroups
            assert all(degree)
            N=len(degree)
            incidence=[(ti[a],len(tails)+hi[b],N+arc_pole[i]) for i,(a,b) in enumerate(arcs)]
            arc_components=[(comp[a],comp[b]) for a,b in arcs]
            assert len({comp[a] for a in tails})==len(tails) and len({comp[b] for b in heads})==len(heads)
            metrics=collections.Counter()
            search_digest=hashlib.sha256()
            best=[]
            deadline=monotonic()+100
            def timecheck():
                if monotonic()>=deadline:raise Budget("100 second conditional-probe budget")
                renew_if_due()
            class Conflict(Exception):pass
            def propagate(dom,initial,forest=True,hall=True):
                q=collections.deque(initial);queued=set(q)
                def put(i,value):
                    old=dom[i];new=old&value
                    if not new:raise Conflict("domain")
                    if old==new:return False
                    dom[i]=new;metrics["domain_restrictions"]+=1
                    for k in incidence[i]:
                        if k not in queued:queued.add(k);q.append(k)
                    return True
                try:
                    while True:
                        while q:
                            k=q.popleft();queued.remove(k);metrics["constraint_revisions"]+=1
                            if metrics["constraint_revisions"]%128==0:timecheck()
                            if k<N:
                                poss=[i for i in degree[k] if dom[i]&2]
                                must=[i for i in poss if dom[i]==2]
                                if not poss or len(must)>1:raise Conflict("degree")
                                if must:
                                    for i in poss:
                                        if i!=must[0]:put(i,1)
                                elif len(poss)==1:put(poss[0],2)
                            else:
                                j=k-N;d=diagrams[j];ids=d["ids"]
                                key=bytes(dom[i] for i in ids);res=cache[j](key)
                                if res is None:raise Conflict("pole")
                                for i,v in zip(ids,res):put(i,v)
                        if forest:
                            succ={};pred=set()
                            for i,(a,b) in enumerate(arc_components):
                                if dom[i]==2:
                                    if a in succ or b in pred or a==b:raise Conflict("forest-degree")
                                    succ[a]=b;pred.add(b)
                            terminal={}
                            for a in range(nc):
                                v=a;visited=set()
                                while v in succ:
                                    if v in visited:raise Conflict("forest-cycle")
                                    visited.add(v);v=succ[v]
                                terminal[a]=v
                            for i,(a,b) in enumerate(arc_components):
                                if dom[i]==3 and terminal[b]==a:
                                    if put(i,1):metrics["cycle_removed"]+=1
                        if q:continue
                        if hall:
                            adj=[[hi[arcs[i][1]] for i in ids if dom[i]&2] for ids in outgroups]
                            metrics["matching_checks"]+=1
                            ok=hall_support(adj)
                            if ok is None:raise Conflict("Hall")
                            for j,ids in enumerate(outgroups):
                                for i in ids:
                                    if dom[i]&2 and hi[arcs[i][1]] not in ok[j]:
                                        if put(i,1):metrics["hall_removed"]+=1
                        if not q:return True
                except Conflict as e:
                    metrics["conflict_"+str(e)]+=1
                    search_digest.update(("conflict:"+str(e)+"\n").encode())
                    return False
            # Root domain restrictions and single-literal conditional consequences.
            # Each completed propagation is a sound necessary-condition inference.
            # A failed assumption gives its complement; a surviving assumption
            # gives all forced literals. No inference is taken from interrupted probes.
            dom=bytearray([3])*len(arcs)
            root_pole_ok=propagate(dom,range(N+len(diagrams)),forest=False,hall=False)
            assert root_pole_ok and dom.count(1)==165 and dom.count(2)==0
            root_ok=propagate(dom,(),forest=True,hall=True)
            assert root_ok
            fixed=[(i,int(v==2)) for i,v in enumerate(dom) if v!=3]
            cuts=set(); completed=[]; interrupted=False
            free=sorted((i for i,v in enumerate(dom) if v==3),key=lambda i:(min(sum(dom[j]&2!=0 for j in degree[k]) for k in incidence[i][:2]),diagrams[arc_pole[i]]["rows"],i))
            for i in free:
                for value in (2,1):
                    if len(cuts)>=50000:break
                    try:
                        timecheck()
                        child=bytearray(dom);child[i]=value
                        ok=propagate(child,incidence[i])
                    except Budget:
                        interrupted=True;break
                    antecedent=(i+1) if value==2 else -(i+1)
                    if not ok:
                        cuts.add((-antecedent,))
                        completed.append(dict(arc=i,assumed=int(value==2),conflict=True,consequences=0))
                    else:
                        new=[]
                        for j,v in enumerate(child):
                            if j!=i and dom[j]==3 and v!=3:
                                consequent=(j+1) if v==2 else -(j+1)
                                new.append(tuple(sorted((-antecedent,consequent))))
                        cuts.update(new[:max(0,50000-len(cuts))])
                        completed.append(dict(arc=i,assumed=int(value==2),conflict=False,consequences=len(new)))
                if interrupted or len(cuts)>=50000:break
            assert completed and cuts
            cuts=sorted(cuts)
            write(out/"conditional-probes.json",dict(root_fixed=fixed,clauses=cuts,completed=completed,interrupted=interrupted,metrics=dict(metrics),arc_order_sha256=sha(json.dumps(arcs,separators=(",",":")).encode()),graph_sha256=info["graph_sha256"]))
            info["conditional_probe_sha256"]=sha((out/"conditional-probes.json").read_bytes())
            info["probe_summary"]=dict(root_fixed=len(fixed),completed=len(completed),conflicts=sum(r["conflict"] for r in completed),clauses=len(cuts),interrupted=interrupted,metrics=dict(metrics))
            renew_if_due()
            stage="unit_flow_model"
            model=cp.CpModel()
            x=[model.new_bool_var("arc_%d_%d"%(a,b)) for a,b in arcs]
            outgoing=collections.defaultdict(list);incoming=collections.defaultdict(list)
            for i,(a,b) in enumerate(arcs):
                outgoing[a].append(x[i]);incoming[b].append(x[i])
            assert set(outgoing)==set(outs) and set(incoming)==set(ins)
            for a in sorted(outs):model.add_exactly_one(outgoing[a])
            for b in sorted(ins):model.add_exactly_one(incoming[b])
            for d in diagrams:
                encode_language(model,x,d)
                renew_if_due()
            for i,v in fixed:model.add(x[i]==v)
            for clause in cuts:model.add_bool_or([x[l-1] if l>0 else ~x[-l-1] for l in clause])
            ranks=rank_forest(model,nc,starts,[(comp[a],comp[b],x[i]) for i,(a,b) in enumerate(arcs)])
            assert not model.validate(),model.validate()
            info.update(variables=len(model.proto.variables),constraints=len(model.proto.constraints),rank_max=nc-1,engine_sha256=engine,controls=smoke)
            pb=dest.with_suffix(".pb")
            assert model.export_to_file(str(pb))
            info["model_proto_sha256"]=sha(pb.read_bytes())
            assert info["model_proto_sha256"] not in prior_model_hashes
            description=dict(arcs=arcs,components=desc["components"],starts=starts,ends=ends,graph_sha256=info["graph_sha256"],model_proto_sha256=info["model_proto_sha256"],variables=info["variables"],constraints=info["constraints"],rank_max=info["rank_max"],conditional_probe_sha256=info["conditional_probe_sha256"],semantics="Unit path flow in every exact signed-span MDD DAG with exact-one physical degrees, rank increments, root GAC restrictions and sound single-literal conditional degree/pole/matching/forest clauses.")
            write(dest.with_suffix(".model.json"),description)
            info["new_model_description_sha256"]=sha(dest.with_suffix(".model.json").read_bytes())
            renew_if_due()
            stage="conflict_learning_candidate_search"
            solver=cp.CpSolver()
            solver.parameters.max_time_in_seconds=240
            solver.parameters.num_search_workers=4
            solver.parameters.random_seed=58
            solver.parameters.linearization_level=2
            solver.parameters.stop_after_first_solution=True
            status=solver.solve(model)
            info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,num_branches=solver.num_branches,num_conflicts=solver.num_conflicts,solver_response=solver.response_stats())
            assert status!=cp.MODEL_INVALID,solver.solution_info()
            candidate=None
            if status in (cp.OPTIMAL,cp.FEASIBLE):
                candidate=[i for i,v in enumerate(x) if solver.value(v)]
                assert len(candidate)==77
                position=[solver.value(v) for v in ranks]
                assert all(position[a]==0 for a in starts)
                assert all(position[comp[arcs[i][1]]]==position[comp[arcs[i][0]]]+1 for i in candidate)
                write(out/"candidate-positions.json",dict(positions=position,selected=[arcs[i] for i in candidate]))
                nxt={comp[arcs[i][0]]:comp[arcs[i][1]] for i in candidate}
                seen_components=set();paths=[]
                for a in starts:
                    p=[a]
                    while p[-1] in nxt:
                        b=nxt[p[-1]]
                        assert b not in p and b not in seen_components
                        p.append(b)
                    assert not (seen_components&set(p))
                    seen_components.update(p);paths.append(p)
                assert seen_components==set(range(nc)) and {p[-1] for p in paths}==set(ends)
                write(out/"candidate-component-paths.json",paths)
            renew_if_due()
            if candidate is not None:
                stage="independent_exact_positive_replay"
                selected=[arcs[i] for i in candidate]
                assert collections.Counter(a for a,b in selected)==collections.Counter(outs)
                assert collections.Counter(b for a,b in selected)==collections.Counter(ins)
                poles=collections.defaultdict(fractions.Fraction)
                for a,b in selected:poles[a+b]+=fractions.Fraction(1,b-a)
                assert all(v==0 for v in poles.values())
                write(dest.with_suffix(".selected.json"),dict(selected=selected))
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
        write(dest.with_suffix(".receipt.json"),info);write(out/"results.json",[info])
        print("RESULT="+json.dumps(info),flush=True)
        state["latest_C96_probed_flow_results"]="cap-search/successor-20261212-c96-probed-flow-58/results.json"
        state["upper_cap_found"]=info["exact_upper_verified"]
        state["next"]=("Verify actual exported proof with current stock official checker and independent same-bytes review." if info["cap_full_replay"] else "Find all48 compatible lower witnesses and Q orbit checks for the exact upper cap." if info["exact_upper_verified"] else "Review exact conditional-probe clauses, unit-flow search and controls; use a distinct construction or materially stronger search. No formal exclusion from a solver outcome.")
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# C96 exact conditional propagation clauses in unit-flow model\n\n224 actual candidate receipts reconciled from immutable Git bytes. The archived exact graph is replayed against integer weights and independent convolution counts. The verified generation55 exact pole support, alternating-cycle matching, degree and forest propagators are used at root and under each tested single literal. Each completed conflict gives a unit clause; each completed forced consequence gives an implication clause. Incomplete probes contribute no clauses. The exact root restrictions and bounded conditional clauses strengthen the previous unit-flow model; the 100-second probe phase and 240-second CP-SAT search are bounded diagnostics. All prior arithmetic and graph provenance remains pinned. The existing small-graph permutation and rational-subset controls, pinned engine and directed-cycle controls run before the search. Positive candidates require independent rational and physical replay, all48 full permutations and Q orbits, the stock official checker and same-bytes independent review. No formal exclusion follows from this solver outcome.\n\n"+json.dumps(info,indent=2)+"\n\nNext: "+state["next"]+"\n"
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
        git(research,"commit","-q","-m","Search C96 unit flow strengthened by exact conditional propagation clauses")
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
