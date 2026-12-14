"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="ab85bcda6816e56319cc4d4789720d1f49af5efd"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
# Reviewed one-commit fast-forward of W09: only MO503885 acceptance/publication
# audit fields changed in STATE.json; the MO316208 checkpoint and all proof inputs
# remain pinned at PARENT. Keep the exact current branch fence independent.
W09_HEAD="29e09a853d2525b3fd034023e294cbe5d5860701"
OLD_CHECKPOINT={"commit":BASE,"path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261213-c96-rank-slack-83/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261213-c96-filtered-rank-84"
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
        if not any(w["id"]==48887260297 and w["head_sha"]=="2ec441866343ab0cf8c630960c1ac37d25a00d2a" and w["status"]=="completed" and w["conclusion"]=="failure" for w in own_runs):raise RuntimeError("Failed preflight terminal evidence changed")
        if not any(w["id"]==48877270397 and w["head_sha"]=="5991e8e166296dd137f5949f1b2901ab48d356f5" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Predecessor terminal evidence changed")
        if not any(w["id"]==48896033364 and w["head_sha"]=="6a26d447979f82a197aa7f6addb78f4b948830e6" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("C88 exact successor terminal evidence changed")
        if not any(w["id"]==48904743707 and w["head_sha"]=="9b6a359e580b4809e1cdde6601d638fb9de87fcf" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 52 host receipt missing")
        if not any(w["id"]==48911784235 and w["head_sha"]=="6f4f88d53d138282cfb057ccbaa795cbde2e8e2c" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 53 terminal receipt missing")
        if not any(w["id"]==48924068845 and w["head_sha"]=="1764f4eae59ef2bd29ebdfd4af231b59ff3ed0c0" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 54 terminal receipt missing")
        if not any(w["id"]==48930030916 and w["head_sha"]=="a8da5f688af63b346afed84cf4b3b20cfd38887d" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 55 terminal receipt missing")
        if not any(w["id"]==48946840049 and w["head_sha"]=="48b798bfb2d6f26e8777cf9e0197d26a96041ae4" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 56 terminal receipt missing")
        if not any(w["id"]==48951262188 and w["head_sha"]=="f4904e3c69e1a76e46ab6936b7dc713a50c5b276" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 57 terminal receipt missing")
        if not any(w["id"]==48956772220 and w["head_sha"]=="ad401664d9be0e811fc59eab376fe8e8d74471dc" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 58 terminal receipt missing")
        if not any(w["id"]==48967933545 and w["head_sha"]=="5816ab8c3d09dea9ce118c6cd8a501eec67ff529" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 59 terminal receipt missing")
        if not any(w["id"]==48973407282 and w["head_sha"]=="c857fda2501c7170fd8505114e57017fb0b87e38" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 60 terminal receipt missing")
        if not any(w["id"]==48984367793 and w["head_sha"]=="e59807851f2c134f51b8480c6815613ec4a414ef" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 61 terminal receipt missing")
        if not any(w["id"]==48990617835 and w["head_sha"]=="ca4890fd2224a19ff25b750420c63a09a32ba417" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 62 terminal receipt missing")
        if not any(w["id"]==48996707350 and w["head_sha"]=="c2c700627e9b1f7255d6574157ef7dc2a815512c" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 63 terminal receipt missing")
        if not any(w["id"]==49002727358 and w["head_sha"]=="b6a15273c34ec8cb4d4c7e7877b1aff3d5289821" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 64 terminal receipt missing")
        if not any(w["id"]==49008901457 and w["head_sha"]=="3aa8661c5616f24334a98d2f2d7ae7151845fcbb" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 65 terminal receipt missing")
        if not any(w["id"]==49014980675 and w["head_sha"]=="804356815c51cab16bfd8b33dbefe47d9dff7e11" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 66 terminal receipt missing")
        if not any(w["id"]==49021121027 and w["head_sha"]=="0e29dcfea1abaa9a27a49936a8a5180a4ed9fda0" and w["status"]=="completed" and w["conclusion"]=="failure" for w in own_runs):raise RuntimeError("Failed generation 67 preflight terminal evidence changed")
        if not any(w["id"]==49027120540 and w["head_sha"]=="95fc593871bd90b50da5f60e03ff23a10ed4ed4d" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 67 terminal receipt missing")
        if not any(w["id"]==49033373258 and w["head_sha"]=="ca32b69aa1a2885dab9dd201cd165fa30666610a" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 68 terminal receipt missing")
        if not any(w["id"]==49039175442 and w["head_sha"]=="1ee94e867a49daef8853d501722cd81b2a4a2970" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 69 terminal receipt missing")
        if not any(w["id"]==49044935154 and w["head_sha"]=="ff330287cc107fdcd3470528738ff76bc82efe61" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 70 terminal receipt missing")
        if not any(w["id"]==49050084586 and w["head_sha"]=="daa2c131e3f3a2a7947130d57ed09233b804da03" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 71 terminal receipt missing")
        if not any(w["id"]==49060841846 and w["head_sha"]=="243b448e6999c848e57698d06db21121d4d8097d" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 72 terminal receipt missing")
        if not any(w["id"]==49065832319 and w["head_sha"]=="5d6439555b1c305f7030df952059202fa4e69f68" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 73 terminal receipt missing")
        if not any(w["id"]==49071264196 and w["head_sha"]=="9e1169d1a2e8f3933fe104e12274aa3903948b56" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 74 terminal receipt missing")
        if not any(w["id"]==49075800044 and w["head_sha"]=="2cbb60b4f04b2cdeb117f9a5249c771ce681819e" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 75 terminal receipt missing")
        if not any(w["id"]==49126442544 and w["head_sha"]=="05f5874a776612ab84cf53c4d35d9d7fac9feff6" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Read-only 260-receipt audit missing")
        if not any(w["id"]==49126848346 and w["head_sha"]=="83da26ecd91e807a80fb301afecdfb6884b87a2f" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 76 terminal receipt missing")
        if not any(w["id"]==49132852124 and w["head_sha"]=="f7bd42c7880c6ee5cebc0b971fad301016ded991" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 77 terminal receipt missing")
        if not any(w["id"]==49139285149 and w["head_sha"]=="60fd524ad9e163efff160eed9f8c728496b89548" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 78 terminal receipt missing")
        if not any(w["id"]==49145563024 and w["head_sha"]=="bb4d2883068047308a67c81b04fa8834d24ec51e" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 79 terminal receipt missing")
        if not any(w["id"]==49152098038 and w["head_sha"]=="ec3e9136669a93c26a5a0b9988d15e5b97048de6" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 80 terminal receipt missing")
        if not any(w["id"]==49158333926 and w["head_sha"]=="1b492f4faf5f4a60c36554346a01ac23fa61b9b5" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 81 terminal receipt missing")
        if not any(w["id"]==49164789959 and w["head_sha"]=="21e6677d934490d36fa14f57780a3b51676e0524" and w["status"]=="completed" and w["conclusion"]=="failure" for w in own_runs):raise RuntimeError("Generation 82 failed receipt-audit preflight evidence changed")
        if not any(w["id"]==49171058155 and w["head_sha"]=="cd3a22c18447efd7f796d2a5c607a16d5834e0cf" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 82 terminal receipt missing")
        if not any(w["id"]==49177697992 and w["head_sha"]=="07f868f5fe2799635456acd78138e2fdcc9c337a" and w["status"]=="completed" and w["conclusion"]=="success" for w in own_runs):raise RuntimeError("Generation 83 terminal receipt missing")
        runs=api("actions/runs?branch="+urllib.parse.quote(known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in runs) or not any(w["id"]==47513069389 and w["head_sha"]=="4c7526068458e96c35fbaf01b305277047e1f297" and w["conclusion"]=="success" for w in runs):raise RuntimeError("Retired parent host terminal evidence changed")
    record=ops["tasks"][KEY]
    if claim:
        if live(record,now) or record["expires_at"] is not None or record["generation"]!=83 or record["run_id"]!="mo316208-cap-auto-20261213-c96-rank-slack-83" or record["checkpoint"]!=OLD_CHECKPOINT:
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
    latest58=root/"cap-search"/"successor-20261212-c96-probed-flow-58"
    for rel,h in json.loads((latest58/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest58/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last58=json.loads((latest58/"results.json").read_text())
    assert len(last58)==1
    prev58=last58[0]
    stem58=latest58/"unfixed-C96-core5-probed-flow"
    assert prev58==json.loads(stem58.with_suffix(".receipt.json").read_text())
    assert (prev58["C"],prev58["shift"],prev58["sink"],prev58["core_id"],prev58["mask"],prev58["status"])==(96,20,30,5,0,"UNKNOWN")
    assert not prev58["exact_upper_verified"] and not prev58["cap_full_replay"] and not prev58["formal_exclusion"]
    assert sha((latest58/"guarded-runner.py").read_bytes())==prev58["source_sha256"]=="b9d7da1bcbc545cbdd9db0f52daef0a65bd7a21ee09828eff236bf4de1d1434b"
    assert sha(stem58.with_suffix(".pb").read_bytes())==prev58["model_proto_sha256"]
    assert sha(stem58.with_suffix(".model.json").read_bytes())==prev58["new_model_description_sha256"]
    assert sha((latest58/"conditional-probes.json").read_bytes())==prev58["conditional_probe_sha256"]
    assert prev58["graph_sha256"]==prev54["automata_sha256"]
    latest59=root/"cap-search"/"successor-20261212-c96-dag-row-cover-59"
    for rel,h in json.loads((latest59/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest59/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last59=json.loads((latest59/"results.json").read_text())
    assert len(last59)==1
    prev59=last59[0]
    assert prev59==json.loads((latest59/"unfixed-C96-core5-dag-row-cover.receipt.json").read_text())
    assert (prev59["C"],prev59["shift"],prev59["sink"],prev59["core_id"],prev59["mask"],prev59["status"])==(96,20,30,5,0,"BUDGET")
    assert prev59["complete_catalogue"] and prev59["nonempty_rows"]==1066364 and prev59["neutral_paths"]==1066919
    assert not prev59["exact_upper_verified"] and not prev59["cap_full_replay"] and not prev59["formal_exclusion"]
    assert sha((latest59/"guarded-runner.py").read_bytes())==prev59["source_sha256"]
    assert prev59["graph_sha256"]==prev54["automata_sha256"]
    import gzip
    for rel,entry in json.loads((latest59/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev59["catalogue_sha256"]
        del raw,z
    previous_stats=json.loads((latest59/"catalogue-progress.json").read_text())
    assert previous_stats["complete"] and sum(p["rows"] for p in previous_stats["poles"])==1066364
    assert max(previous_stats["poles"],key=lambda p:p["rows"])["S"]==92
    assert next(p for p in previous_stats["poles"] if p["S"]==92)["rows"]==726661
    latest60=root/"cap-search"/"successor-20261212-c96-split-pole-60"
    for rel,h in json.loads((latest60/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest60/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last60=json.loads((latest60/"results.json").read_text())
    assert len(last60)==1
    prev60=last60[0]
    assert prev60==json.loads((latest60/"unfixed-C96-core5-split-pole.receipt.json").read_text())
    assert (prev60["C"],prev60["shift"],prev60["sink"],prev60["core_id"],prev60["mask"],prev60["status"])==(96,20,30,5,0,"BUDGET")
    assert prev60["factorized_catalogue_complete"] and prev60["solver_rows"]==435191 and prev60["sparse_links"]==10236349
    assert not prev60["exact_upper_verified"] and not prev60["cap_full_replay"] and not prev60["formal_exclusion"]
    assert sha((latest60/"guarded-runner.py").read_bytes())==prev60["source_sha256"]
    assert sha((latest60/"secondary-row-dlx.cpp").read_bytes())==prev60["cpp_source_sha256"]
    assert sha((latest60/"unfixed-C96-core5-split-pole.model.json").read_bytes())==prev60["new_model_description_sha256"]
    assert prev60["graph_sha256"]==prev54["automata_sha256"]
    for rel,entry in json.loads((latest60/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev60["catalogue_sha256"]
        del raw,z
    latest61=root/"cap-search"/"successor-20261212-c96-tag-aware-cover-61"
    for rel,h in json.loads((latest61/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest61/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last61=json.loads((latest61/"results.json").read_text())
    assert len(last61)==1
    prev61=last61[0]
    assert prev61==json.loads((latest61/"unfixed-C96-core5-tag-aware-cover.receipt.json").read_text())
    assert (prev61["C"],prev61["shift"],prev61["sink"],prev61["core_id"],prev61["mask"],prev61["status"])==(96,20,30,5,0,"BUDGET")
    assert prev61["factorized_catalogue_complete"] and prev61["solver_rows"]==435191 and prev61["sparse_links"]==10236349
    assert not prev61["exact_upper_verified"] and not prev61["cap_full_replay"] and not prev61["formal_exclusion"]
    assert sha((latest61/"guarded-runner.py").read_bytes())==prev61["source_sha256"]
    assert sha((latest61/"secondary-row-dlx.cpp").read_bytes())==prev61["cpp_source_sha256"]
    assert sha((latest61/"unfixed-C96-core5-tag-aware-cover.model.json").read_bytes())==prev61["new_model_description_sha256"]
    assert prev61["graph_sha256"]==prev54["automata_sha256"]
    for rel,entry in json.loads((latest61/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev61["catalogue_sha256"]
        del raw,z
    latest62=root/"cap-search"/"successor-20261212-c96-cycle-memo-cover-62"
    for rel,h in json.loads((latest62/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    prev62=json.loads((latest62/"results.json").read_text())[0]
    assert json.loads((latest62/"unfixed-C96-core5-cycle-memo-cover.receipt.json").read_text())==prev62
    assert (prev62["C"],prev62["shift"],prev62["sink"],prev62["core_id"],prev62["mask"],prev62["status"])==(96,20,30,5,0,"BUDGET")
    assert prev62["factorized_catalogue_complete"] and prev62["solver_rows"]==435191 and prev62["sparse_links"]==10236349
    assert not prev62["exact_upper_verified"] and not prev62["cap_full_replay"] and not prev62["formal_exclusion"]
    assert prev62["search"]["memo_hits"]==0 and prev62["search"]["memo_inserts"]==150000
    assert sha((latest62/"guarded-runner.py").read_bytes())==prev62["source_sha256"]
    assert sha((latest62/"secondary-row-dlx.cpp").read_bytes())==prev62["cpp_source_sha256"]
    assert sha((latest62/"unfixed-C96-core5-cycle-memo-cover.model.json").read_bytes())==prev62["new_model_description_sha256"]
    assert prev62["graph_sha256"]==prev54["automata_sha256"]
    for rel,entry in json.loads((latest62/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev62["catalogue_sha256"]
        del raw,z
    latest63=root/"cap-search"/"successor-20261212-c96-pair-domain-cover-63"
    for rel,h in json.loads((latest63/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest63/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last63=json.loads((latest63/"results.json").read_text())
    assert len(last63)==1
    prev63=last63[0]
    assert prev63==json.loads((latest63/"unfixed-C96-core5-pair-domain-cover.receipt.json").read_text())
    assert (prev63["C"],prev63["shift"],prev63["sink"],prev63["core_id"],prev63["mask"],prev63["status"])==(96,20,30,5,0,"BUDGET")
    assert prev63["factorized_catalogue_complete"] and prev63["solver_rows"]==435191 and prev63["sparse_links"]==10236349
    assert not prev63["exact_upper_verified"] and not prev63["cap_full_replay"] and not prev63["formal_exclusion"]
    assert prev63["search"]["pair_zero_prunes"]==59703 and prev63["search"]["max_depth"]==13
    assert sha((latest63/"guarded-runner.py").read_bytes())==prev63["source_sha256"]=="c67deba24722721147f92d0a152d9d06330174e79ec2634cc02427eb3ea2dc39"
    assert sha((latest63/"secondary-row-dlx.cpp").read_bytes())==prev63["cpp_source_sha256"]
    assert sha((latest63/"unfixed-C96-core5-pair-domain-cover.model.json").read_bytes())==prev63["new_model_description_sha256"]
    assert prev63["graph_sha256"]==prev54["automata_sha256"]
    assert prev63["catalogue_sha256"]==prev60["catalogue_sha256"]
    for rel,entry in json.loads((latest63/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev63["catalogue_sha256"]
        del raw,z
    latest64=root/"cap-search"/"successor-20261212-c96-joint-domain-cover-64"
    for rel,h in json.loads((latest64/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest64/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last64=json.loads((latest64/"results.json").read_text())
    assert len(last64)==1
    prev64=last64[0]
    assert prev64==json.loads((latest64/"unfixed-C96-core5-joint-domain-cover.receipt.json").read_text())
    assert (prev64["C"],prev64["shift"],prev64["sink"],prev64["core_id"],prev64["mask"],prev64["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev64["exact_upper_verified"] and not prev64["cap_full_replay"] and not prev64["formal_exclusion"]
    assert prev64["search"]["joint_zero_prunes"]==195 and prev64["search"]["max_depth"]==13
    assert prev64["catalogue_sha256"]==prev60["catalogue_sha256"] and prev64["graph_sha256"]==prev54["automata_sha256"]
    assert sha((latest64/"guarded-runner.py").read_bytes())==prev64["source_sha256"]=="789b5c1da925c79fb6d12c07d737c5b929bde90c83e1d8cbfb02f915025cdc4e"
    assert sha((latest64/"secondary-row-dlx.cpp").read_bytes())==prev64["cpp_source_sha256"]=="d7a1c4b8be00b78168e374e24f4ef7c30848a7c615b488b0271d08fd49bd5eb2"
    assert sha((latest64/"unfixed-C96-core5-joint-domain-cover.model.json").read_bytes())==prev64["new_model_description_sha256"]
    for rel,entry in json.loads((latest64/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev64["catalogue_sha256"]
        del raw,z
    latest65=root/"cap-search"/"successor-20261212-c96-persistent-domain-cover-65"
    for rel,h in json.loads((latest65/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest65/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last65=json.loads((latest65/"results.json").read_text())
    assert len(last65)==1
    prev65=last65[0]
    assert prev65==json.loads((latest65/"unfixed-C96-core5-persistent-domain-cover.receipt.json").read_text())
    assert (prev65["C"],prev65["shift"],prev65["sink"],prev65["core_id"],prev65["mask"],prev65["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev65["exact_upper_verified"] and not prev65["cap_full_replay"] and not prev65["formal_exclusion"]
    assert prev65["search"]["inherited_removed"]==prev65["search"]["inherited_restored"]==548748
    assert prev65["catalogue_sha256"]==prev60["catalogue_sha256"] and prev65["graph_sha256"]==prev54["automata_sha256"]
    assert sha((latest65/"guarded-runner.py").read_bytes())==prev65["source_sha256"]=="76abdedcab0c356d2a7ad141c848f496c3e757a4eb4fd3263388d70b887432f5"
    assert sha((latest65/"secondary-row-dlx.cpp").read_bytes())==prev65["cpp_source_sha256"]=="06f2d43ad48f50e03b8f1fc3c6d9d37132c22bd327f2dc1c8a0a9b287f2b2d5d"
    assert sha((latest65/"unfixed-C96-core5-persistent-domain-cover.model.json").read_bytes())==prev65["new_model_description_sha256"]
    for rel,entry in json.loads((latest65/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev65["catalogue_sha256"]
        del raw,z
    latest66=root/"cap-search"/"successor-20261212-c96-column-implication-cover-66"
    for rel,h in json.loads((latest66/"MANIFEST.json").read_text()).items():
        raw=(research/rel).read_bytes()
        assert sha(raw)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
    for rel,h in json.loads((latest66/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    last66=json.loads((latest66/"results.json").read_text())
    assert len(last66)==1
    prev66=last66[0]
    assert prev66==json.loads((latest66/"unfixed-C96-core5-column-implication-cover.receipt.json").read_text())
    assert (prev66["C"],prev66["shift"],prev66["sink"],prev66["core_id"],prev66["mask"],prev66["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev66["exact_upper_verified"] and not prev66["cap_full_replay"] and not prev66["formal_exclusion"]
    assert prev66["search"]["inherited_removed"]==prev66["search"]["inherited_restored"]==23659131
    assert prev66["search"]["intersection_hits"]==59762050
    assert prev66["catalogue_sha256"]==prev60["catalogue_sha256"] and prev66["graph_sha256"]==prev54["automata_sha256"]
    assert sha((latest66/"guarded-runner.py").read_bytes())==prev66["source_sha256"]=="7a77f940d536b6e3cecf86002a09d015c08dd5cbf961b1909db15cc46ac92ae1"
    assert sha((latest66/"secondary-row-dlx.cpp").read_bytes())==prev66["cpp_source_sha256"]=="2f901131f9e562f3e6914207325633591d3ca47c17ae3df503c6ed45410bfc9d"
    assert sha((latest66/"unfixed-C96-core5-column-implication-cover.model.json").read_bytes())==prev66["new_model_description_sha256"]
    for rel,entry in json.loads((latest66/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw=gzip.decompress(z)
        assert len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]==prev66["catalogue_sha256"]
        del raw,z
    # Reconcile released generation 67 and every archived artifact before work.
    latest67=root/"cap-search/successor-20261212-c96-joint-column-cover-67"
    last67=json.loads((latest67/"results.json").read_text())
    assert len(last67)==1
    prev67=last67[0]
    assert prev67==json.loads((latest67/"unfixed-C96-core5-joint-column-cover.receipt.json").read_text())
    assert (prev67["C"],prev67["shift"],prev67["sink"],prev67["core_id"],prev67["mask"],prev67["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev67["exact_upper_verified"] and not prev67["cap_full_replay"] and not prev67["formal_exclusion"]
    assert prev67["search"]["inherited_removed"]==prev67["search"]["inherited_restored"]==25608182
    assert prev67["search"]["joint_implication_hits"]==43624864
    assert prev67["catalogue_sha256"]==prev60["catalogue_sha256"] and prev67["graph_sha256"]==prev54["automata_sha256"]
    assert sha((latest67/"guarded-runner.py").read_bytes())==prev67["source_sha256"]=="bf9bc6feef5831de00713bcaa6c8168c345b81fbae8b28a620be77575143f5ad"
    assert sha((latest67/"secondary-row-dlx.cpp").read_bytes())==prev67["cpp_source_sha256"]=="ad261d8490e85c744ab65b754159282e56fc05f2573cc753c3ee38e2530db0b6"
    assert sha((latest67/"unfixed-C96-core5-joint-column-cover.model.json").read_bytes())==prev67["new_model_description_sha256"]
    old_control=json.loads((latest67/"dependency-preflight.json").read_text())
    assert old_control["actual_receipts"]==242 and len(old_control["controls"])==252
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in old_control["controls"])
    for rel,h in json.loads((latest67/"MANIFEST.json").read_text()).items():
        raw67=(research/rel).read_bytes()
        assert sha(raw67)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw67)
    for rel,h in json.loads((latest67/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest67/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw67=gzip.decompress(z)
        assert len(raw67)==entry["bytes"] and sha(raw67)==entry["sha256"]==prev67["catalogue_sha256"]
        del raw67,z
    latest68=root/"cap-search/successor-20261212-c96-promoted-column-cover-68"
    last68=json.loads((latest68/"results.json").read_text())
    assert len(last68)==1
    prev68=last68[0]
    assert prev68==json.loads((latest68/"unfixed-C96-core5-promoted-column-cover.receipt.json").read_text())
    assert (prev68["C"],prev68["shift"],prev68["sink"],prev68["core_id"],prev68["mask"],prev68["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev68["exact_upper_verified"] and not prev68["cap_full_replay"] and not prev68["formal_exclusion"]
    assert prev68["search"]["promoted_columns"]==prev68["search"]["demoted_columns"]==87739
    assert prev68["search"]["inherited_removed"]==prev68["search"]["inherited_restored"]==26196880
    assert prev68["catalogue_sha256"]==prev60["catalogue_sha256"]
    assert sha((latest68/"guarded-runner.py").read_bytes())==prev68["source_sha256"]=="e0a5dc0a9367be8ace9caa216ead6db939285fbbc0c92ff5de74de73fa3098c2"
    assert sha((latest68/"secondary-row-dlx.cpp").read_bytes())==prev68["cpp_source_sha256"]=="6df452694b5d35c273485984e627021608ec0257d7748ade2e353532b1582692"
    assert sha((latest68/"unfixed-C96-core5-promoted-column-cover.model.json").read_bytes())==prev68["new_model_description_sha256"]
    old_control=json.loads((latest68/"dependency-preflight.json").read_text())
    assert old_control["actual_receipts"]==244 and len(old_control["controls"])==276
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in old_control["controls"])
    for rel,h in json.loads((latest68/"MANIFEST.json").read_text()).items():
        raw68=(research/rel).read_bytes()
        assert sha(raw68)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw68)
    for rel,h in json.loads((latest68/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest68/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw68=gzip.decompress(z)
        assert len(raw68)==entry["bytes"] and sha(raw68)==entry["sha256"]==prev68["catalogue_sha256"]
        del raw68,z
    latest69=root/"cap-search/successor-20261212-c96-midpoint-support-cover-69"
    last69=json.loads((latest69/"results.json").read_text())
    assert len(last69)==1
    prev69=last69[0]
    assert prev69==json.loads((latest69/"unfixed-C96-core5-midpoint-support-cover.receipt.json").read_text())
    assert (prev69["C"],prev69["shift"],prev69["sink"],prev69["core_id"],prev69["mask"],prev69["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev69["exact_upper_verified"] and not prev69["cap_full_replay"] and not prev69["formal_exclusion"]
    assert prev69["search"]["promoted_columns"]==prev69["search"]["demoted_columns"]==67142
    assert prev69["search"]["inherited_removed"]==prev69["search"]["inherited_restored"]==29139814
    assert prev69["search"]["initial_common_tags"]==3078 and prev69["search"]["promoted_branch_nodes"]==5
    assert prev69["catalogue_sha256"]==prev60["catalogue_sha256"]
    assert sha((latest69/"guarded-runner.py").read_bytes())==prev69["source_sha256"]=="acd0962820ce913409e1907f265c2d8bed1fe96733cc9d0e5d02e8a2711ddeb0"
    assert sha((latest69/"secondary-row-dlx.cpp").read_bytes())==prev69["cpp_source_sha256"]=="719083369617903f6d661dd13b6748b81be9c55d7d0123375ea76e0c1212c42e"
    assert sha((latest69/"unfixed-C96-core5-midpoint-support-cover.model.json").read_bytes())==prev69["new_model_description_sha256"]
    old_control=json.loads((latest69/"dependency-preflight.json").read_text())
    assert old_control["actual_receipts"]==246 and len(old_control["controls"])==302
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in old_control["controls"])
    for rel,h in json.loads((latest69/"MANIFEST.json").read_text()).items():
        raw69=(research/rel).read_bytes()
        assert sha(raw69)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw69)
    for rel,h in json.loads((latest69/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest69/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw69=gzip.decompress(z)
        assert len(raw69)==entry["bytes"] and sha(raw69)==entry["sha256"]==prev69["catalogue_sha256"]
        del raw69,z
    latest70=root/"cap-search/successor-20261213-c96-midpoint-portfolio-70"
    last70=json.loads((latest70/"results.json").read_text())
    assert len(last70)==1
    prev70=last70[0]
    assert prev70==json.loads((latest70/"unfixed-C96-core5-midpoint-portfolio.receipt.json").read_text())
    assert (prev70["C"],prev70["shift"],prev70["sink"],prev70["core_id"],prev70["mask"],prev70["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev70["exact_upper_verified"] and not prev70["cap_full_replay"] and not prev70["formal_exclusion"]
    assert prev70["catalogue_sha256"]==prev60["catalogue_sha256"]
    assert prev70["search"]["nodes"]==240839 and prev70["search"]["initial_common_tags"]==3078
    assert prev70["search"]["inherited_removed"]==prev70["search"]["inherited_restored"]==31492201
    assert prev70["search"]["promoted_columns"]==prev70["search"]["demoted_columns"]==172599
    tag_log=prev70["search"]["tag_trial_log"]
    import collections
    assert collections.Counter(t[2] for t in tag_log)=={"EXHAUSTED":252,"DEFERRED":149,"BUDGET":1}
    assert len({t[0] for t in tag_log})==len(tag_log)==402
    assert all(t[1]==1024 for t in tag_log if t[2]=="DEFERRED")
    assert sum(t[1] for t in tag_log)==prev70["search"]["nodes"]
    attempted_tags=sorted(t[0] for t in tag_log)
    exhausted_tags=sorted(t[0] for t in tag_log if t[2]=="EXHAUSTED")
    assert sha((latest70/"guarded-runner.py").read_bytes())==prev70["source_sha256"]=="7c65acbab6d84f90b71b6923b88935af35a4916905b76053cc3be05e606c7090"
    assert sha((latest70/"secondary-row-dlx.cpp").read_bytes())==prev70["cpp_source_sha256"]=="3dcb5c63e13ed28ca0b9095779593ebe1171e7a2ed79746b3afdd7b26b5412ea"
    assert sha((latest70/"unfixed-C96-core5-midpoint-portfolio.model.json").read_bytes())==prev70["new_model_description_sha256"]
    old_control=json.loads((latest70/"dependency-preflight.json").read_text())
    assert old_control["actual_receipts"]==248 and len(old_control["controls"])==328
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in old_control["controls"])
    for rel,h in json.loads((latest70/"MANIFEST.json").read_text()).items():
        raw70=(research/rel).read_bytes()
        assert sha(raw70)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw70)
    for rel,h in json.loads((latest70/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest70/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw70=gzip.decompress(z)
        assert len(raw70)==entry["bytes"] and sha(raw70)==entry["sha256"]==prev70["catalogue_sha256"]
        del raw70,z
    # Reconcile the exact released generation 71 receipts, catalogue and source.
    latest71=root/"cap-search/successor-20261213-c96-frontier-portfolio-71"
    last71=json.loads((latest71/"results.json").read_text())
    assert len(last71)==1
    prev71=last71[0]
    assert prev71==json.loads((latest71/"unfixed-C96-core5-frontier-portfolio.receipt.json").read_text())
    assert (prev71["C"],prev71["shift"],prev71["sink"],prev71["core_id"],prev71["mask"],prev71["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev71["exact_upper_verified"] and not prev71["cap_full_replay"] and not prev71["formal_exclusion"]
    assert prev71["catalogue_sha256"]==prev70["catalogue_sha256"]==prev60["catalogue_sha256"]
    assert prev71["graph_sha256"]==prev70["graph_sha256"]
    assert prev71["search"]["nodes"]==101032 and prev71["search"]["initial_common_tags"]==3078
    assert prev71["search"]["inherited_removed"]==prev71["search"]["inherited_restored"]==10295464
    assert prev71["search"]["promoted_columns"]==prev71["search"]["demoted_columns"]==62956
    tag_log71=prev71["search"]["tag_trial_log"]
    assert collections.Counter(t[2] for t in tag_log71)=={"EXHAUSTED":66,"DEFERRED":2,"BUDGET":1}
    assert len({t[0] for t in tag_log71})==len(tag_log71)==69
    assert not ({t[0] for t in tag_log}&{t[0] for t in tag_log71})
    assert all(t[1]==4096 for t in tag_log71 if t[2]=="DEFERRED")
    assert sum(t[1] for t in tag_log71)==prev71["search"]["nodes"]
    combined_log=tag_log+tag_log71
    assert len({t[0] for t in combined_log})==len(combined_log)==471
    assert collections.Counter(t[2] for t in combined_log)=={"EXHAUSTED":318,"DEFERRED":151,"BUDGET":2}
    attempted_tags=sorted(t[0] for t in combined_log)
    exhausted_tags=sorted(t[0] for t in combined_log if t[2]=="EXHAUSTED")
    assert sha((latest71/"guarded-runner.py").read_bytes())==prev71["source_sha256"]=="952120ac7d7c82ef511d88bc4df780727858ea2c1fa23bae3a53f65f9429763d"
    assert sha((latest71/"secondary-row-dlx.cpp").read_bytes())==prev71["cpp_source_sha256"]=="6a8665d47354acbdf5a565fdc81ee34f04f435b609bd17513f48c7ac82402ba9"
    assert sha((latest71/"unfixed-C96-core5-frontier-portfolio.model.json").read_bytes())==prev71["new_model_description_sha256"]
    old_control=json.loads((latest71/"dependency-preflight.json").read_text())
    assert old_control["actual_receipts"]==250 and len(old_control["controls"])==331
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in old_control["controls"])
    for rel,h in json.loads((latest71/"MANIFEST.json").read_text()).items():
        raw71=(research/rel).read_bytes()
        assert sha(raw71)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw71)
    for rel,h in json.loads((latest71/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest71/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw71=gzip.decompress(z)
        assert len(raw71)==entry["bytes"] and sha(raw71)==entry["sha256"]==prev71["catalogue_sha256"]
        del raw71,z
    latest72=root/"cap-search/successor-20261213-c96-root-half-support-72"
    prev72=json.loads((latest72/"results.json").read_text())[0]
    assert prev72==json.loads((latest72/"unfixed-C96-core5-root-half-support.receipt.json").read_text())
    assert (prev72["C"],prev72["shift"],prev72["sink"],prev72["core_id"],prev72["mask"],prev72["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev72["exact_upper_verified"] and not prev72["cap_full_replay"] and not prev72["formal_exclusion"]
    assert prev72["catalogue_sha256"]==prev71["catalogue_sha256"] and prev72["graph_sha256"]==prev71["graph_sha256"]
    z72=prev72["search"]
    assert z72["nodes"]==271270 and z72["inherited_removed"]==z72["inherited_restored"]==36758498
    assert z72["root_pair_domains"]==3078 and z72["root_pair_checks"]==z72["root_compatible_pairs"]==726662 and z72["root_pair_unsupported_rows"]==0
    tag_log72=z72["tag_trial_log"]
    assert len({t[0] for t in tag_log72})==len(tag_log72)==304
    assert collections.Counter(t[2] for t in tag_log72)=={"EXHAUSTED":79,"DEFERRED":224,"BUDGET":1}
    assert not ({t[0] for t in combined_log}&{t[0] for t in tag_log72})
    assert sum(t[1] for t in tag_log72)==z72["nodes"]
    combined72=combined_log+tag_log72
    assert len({t[0] for t in combined72})==775
    assert collections.Counter(t[2] for t in combined72)=={"EXHAUSTED":397,"DEFERRED":375,"BUDGET":3}
    assert sha((latest72/"guarded-runner.py").read_bytes())==prev72["source_sha256"]=="fea40aec2e65ad77c37b8a7ff353c59092023ac7a981c43b983529aea0e8f19b"
    assert sha((latest72/"secondary-row-dlx.cpp").read_bytes())==prev72["cpp_source_sha256"]=="b3fe9f40459a483294c380dd262187bc3478d29318462e3a44712f49bff0d659"
    assert sha((latest72/"unfixed-C96-core5-root-half-support.model.json").read_bytes())==prev72["new_model_description_sha256"]
    control72=json.loads((latest72/"dependency-preflight.json").read_text())
    assert control72["actual_receipts"]==252 and len(control72["controls"])==344
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control72["controls"])
    for rel,h in json.loads((latest72/"MANIFEST.json").read_text()).items():
        raw72=(research/rel).read_bytes()
        assert sha(raw72)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw72)
    for rel,h in json.loads((latest72/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest72/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw72=gzip.decompress(z)
        assert len(raw72)==entry["bytes"] and sha(raw72)==entry["sha256"]==prev72["catalogue_sha256"]
        del raw72,z
    latest73=root/"cap-search/successor-20261213-c96-edge-first-cover-73"
    prev73=json.loads((latest73/"results.json").read_text())[0]
    assert prev73==json.loads((latest73/"unfixed-C96-core5-edge-first-cover.receipt.json").read_text())
    assert (prev73["C"],prev73["shift"],prev73["sink"],prev73["core_id"],prev73["mask"],prev73["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev73["exact_upper_verified"] and not prev73["cap_full_replay"] and not prev73["formal_exclusion"]
    assert prev73["catalogue_sha256"]==prev72["catalogue_sha256"] and prev73["graph_sha256"]==prev72["graph_sha256"]
    z73=prev73["search"]
    assert z73["nodes"]==260178 and z73["max_physical_edges"]==38 and z73["inherited_removed"]==z73["inherited_restored"]==36013988
    tag_log73=z73["tag_trial_log"]
    assert len({t[0] for t in tag_log73})==len(tag_log73)==268
    assert collections.Counter(t[2] for t in tag_log73)=={"EXHAUSTED":32,"DEFERRED":235,"BUDGET":1}
    assert not ({t[0] for t in combined72}&{t[0] for t in tag_log73})
    assert sum(t[1] for t in tag_log73)==z73["nodes"]
    combined73=combined72+tag_log73
    assert len({t[0] for t in combined73})==1043
    assert collections.Counter(t[2] for t in combined73)=={"EXHAUSTED":429,"DEFERRED":610,"BUDGET":4}
    coverage73=dict(z73["tag_edge_coverage"])
    assert len(coverage73)==len(tag_log73) and set(coverage73)=={t[0] for t in tag_log73}
    assert all(0<=v<=77 for v in coverage73.values())
    deep_scores={t:coverage73[t] for t,n,o in tag_log73 if o!="EXHAUSTED"}
    assert len(deep_scores)==236 and deep_scores[12896]==deep_scores[13904]==38 and max(deep_scores.values())==38
    assert sha((latest73/"guarded-runner.py").read_bytes())==prev73["source_sha256"]=="67e7f5e98b3e5225b5f468f42c265783127ed2207720c4ea231bd48b9008a652"
    assert sha((latest73/"secondary-row-dlx.cpp").read_bytes())==prev73["cpp_source_sha256"]=="023742d4cbb83083d57596f608120a69aeb3e96403faa62772b547c74db76e8b"
    assert sha((latest73/"unfixed-C96-core5-edge-first-cover.model.json").read_bytes())==prev73["new_model_description_sha256"]
    control73=json.loads((latest73/"dependency-preflight.json").read_text())
    assert control73["actual_receipts"]==254 and len(control73["controls"])==369
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control73["controls"])
    for rel,h in json.loads((latest73/"MANIFEST.json").read_text()).items():
        raw73=(research/rel).read_bytes()
        assert sha(raw73)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw73)
    for rel,h in json.loads((latest73/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest73/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw73=gzip.decompress(z)
        assert len(raw73)==entry["bytes"] and sha(raw73)==entry["sha256"]==prev73["catalogue_sha256"]
        del raw73,z
    # Reconcile generation 74 exact bytes, controls and revisited tag outcomes.
    latest74=root/"cap-search/successor-20261213-c96-coverage-deepening-74"
    prev74=json.loads((latest74/"results.json").read_text())[0]
    assert prev74==json.loads((latest74/"unfixed-C96-core5-coverage-deepening.receipt.json").read_text())
    assert (prev74["C"],prev74["shift"],prev74["sink"],prev74["core_id"],prev74["mask"],prev74["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev74["exact_upper_verified"] and not prev74["cap_full_replay"] and not prev74["formal_exclusion"]
    assert prev74["catalogue_sha256"]==prev73["catalogue_sha256"] and prev74["graph_sha256"]==prev73["graph_sha256"]
    z74=prev74["search"]
    assert z74["nodes"]==484563 and z74["max_physical_edges"]==41 and z74["inherited_removed"]==z74["inherited_restored"]==66229002
    assert z74["promoted_columns"]==z74["demoted_columns"]==323289
    tag_log74=z74["tag_trial_log"]
    assert len({t[0] for t in tag_log74})==len(tag_log74)==49
    assert collections.Counter(t[2] for t in tag_log74)=={"EXHAUSTED":35,"DEFERRED":13,"BUDGET":1}
    assert {t[0] for t in tag_log74}<=set(deep_scores)
    assert sum(t[1] for t in tag_log74)==z74["nodes"]
    coverage74=dict(z74["tag_edge_coverage"])
    assert len(coverage74)==len(tag_log74) and set(coverage74)=={t[0] for t in tag_log74}
    assert max(coverage74.values())==41 and coverage74[14704]==41
    latest_outcomes={t:o for t,n,o in combined73}
    latest_outcomes.update({t:o for t,n,o in tag_log74})
    counts74=collections.Counter(latest_outcomes.values())
    assert len(latest_outcomes)==1043 and counts74["EXHAUSTED"]==464
    assert sha((latest74/"guarded-runner.py").read_bytes())==prev74["source_sha256"]=="976c357e6a9cf8d136dbc7d0b8c6abb24276418188547f01cb9121e62c65c1dd"
    assert sha((latest74/"secondary-row-dlx.cpp").read_bytes())==prev74["cpp_source_sha256"]=="2ce65d11c1efaf6e59c5f004f6749e48ed64122254c4a8d98cc288d620ff3ad1"
    assert sha((latest74/"unfixed-C96-core5-coverage-deepening.model.json").read_bytes())==prev74["new_model_description_sha256"]
    control74=json.loads((latest74/"dependency-preflight.json").read_text())
    assert control74["actual_receipts"]==256 and len(control74["controls"])==395
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control74["controls"])
    for rel,h in json.loads((latest74/"MANIFEST.json").read_text()).items():
        raw74=(research/rel).read_bytes()
        assert sha(raw74)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw74)
    for rel,h in json.loads((latest74/"frozen-inputs.json").read_text()).items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest74/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw74=gzip.decompress(z)
        assert len(raw74)==entry["bytes"] and sha(raw74)==entry["sha256"]==prev74["catalogue_sha256"]
        del raw74,z
    latest75=root/"cap-search"/"successor-20261213-c96-disjoint-pole-hall-75"
    prev75=json.loads((latest75/"unfixed-C96-core5-disjoint-pole-hall.receipt.json").read_text())
    assert json.loads((latest75/"results.json").read_text())==[prev75]
    assert (prev75["C"],prev75["shift"],prev75["sink"],prev75["core_id"],prev75["mask"],prev75["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev75["exact_upper_verified"] and not prev75["cap_full_replay"] and not prev75["formal_exclusion"]
    assert prev75["catalogue_sha256"]==prev74["catalogue_sha256"] and prev75["graph_sha256"]==prev74["graph_sha256"]
    z75=prev75["search"]
    assert z75["nodes"]==252096 and z75["max_physical_edges"]==38 and z75["inherited_removed"]==z75["inherited_restored"]==34378458
    assert z75["promoted_columns"]==z75["demoted_columns"]==170819 and z75["pole_hall_calls"]==232092 and z75["pole_hall_prunes"]==67897
    tag_log75=z75["tag_trial_log"]
    assert len({t[0] for t in tag_log75})==len(tag_log75)==141
    assert not ({t[0] for t in tag_log75}&set(latest_outcomes))
    assert sum(t[1] for t in tag_log75)==z75["nodes"]
    assert max(dict(z75["tag_edge_coverage"]).values())==38
    latest_outcomes75=dict(latest_outcomes)
    latest_outcomes75.update({t:o for t,n,o in tag_log75})
    counts75=collections.Counter(latest_outcomes75.values())
    assert len(latest_outcomes75)==1184 and counts75["EXHAUSTED"]==499
    assert sha((latest75/"guarded-runner.py").read_bytes())==prev75["source_sha256"]=="49ada090f2c9ed6f7d293699a78973995a76fd2cd98b581265d70fa059df824f"
    assert sha((latest75/"secondary-row-dlx.cpp").read_bytes())==prev75["cpp_source_sha256"]=="00237ec218b1655d5e0f511b79ac054fd54e11cd9ccfa3ff2e4e8c59d5ac5dd1"
    assert sha((latest75/"unfixed-C96-core5-disjoint-pole-hall.model.json").read_bytes())==prev75["new_model_description_sha256"]
    control75=json.loads((latest75/"dependency-preflight.json").read_text())
    assert control75["actual_receipts"]==258 and len(control75["controls"])==422
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control75["controls"])
    for rel,h in json.loads((latest75/"MANIFEST.json").read_text()).items():
        raw75=(research/rel).read_bytes()
        assert sha(raw75)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw75)
    prior75=json.loads((latest75/"frozen-inputs.json").read_text())
    for rel,h in prior75.items():
        assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest75/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw75=gzip.decompress(z)
        assert len(raw75)==entry["bytes"] and sha(raw75)==entry["sha256"]==prev75["catalogue_sha256"]
        del raw75,z
    latest76=root/"cap-search"/"successor-20261213-c96-hall-matching-support-76"
    prev76=json.loads((latest76/"unfixed-C96-core5-hall-matching-support.receipt.json").read_text())
    assert json.loads((latest76/"results.json").read_text())==[prev76]
    assert (prev76["C"],prev76["shift"],prev76["sink"],prev76["core_id"],prev76["mask"],prev76["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev76["exact_upper_verified"] and not prev76["cap_full_replay"] and not prev76["formal_exclusion"]
    assert prev76["catalogue_sha256"]==prev75["catalogue_sha256"] and prev76["graph_sha256"]==prev75["graph_sha256"]
    z76=prev76["search"]
    assert z76["nodes"]==264541 and z76["max_physical_edges"]==38
    assert z76["matching_forced"]==299163 and z76["matching_removed"]==99144
    assert z76["inherited_removed"]==z76["inherited_restored"]==39280398
    assert z76["promoted_columns"]==z76["demoted_columns"]==391638
    tag_log76=z76["tag_trial_log"]
    assert len({t[0] for t in tag_log76})==len(tag_log76)==138
    assert not ({t[0] for t in tag_log76}&set(latest_outcomes75))
    assert sum(t[1] for t in tag_log76)==z76["nodes"]
    latest_outcomes76=dict(latest_outcomes75)
    latest_outcomes76.update({t:o for t,n,o in tag_log76})
    counts76=collections.Counter(latest_outcomes76.values())
    assert len(latest_outcomes76)==1322 and counts76["EXHAUSTED"]==521
    assert sha((latest76/"guarded-runner.py").read_bytes())==prev76["source_sha256"]=="fb6897e88e9c3fc6428af887471ac743ee955c763794849918f1c8e79f7afbd5"
    assert sha((latest76/"secondary-row-dlx.cpp").read_bytes())==prev76["cpp_source_sha256"]=="315863265a0a5e8b5928fca8fb95465f18cd9de2036c7886692fa2ebb38c72ff"
    assert sha((latest76/"unfixed-C96-core5-hall-matching-support.model.json").read_bytes())==prev76["new_model_description_sha256"]
    control76=json.loads((latest76/"dependency-preflight.json").read_text())
    assert control76["actual_receipts"]==260 and len(control76["controls"])==452
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control76["controls"])
    for rel,h in json.loads((latest76/"MANIFEST.json").read_text()).items():
        raw76=(research/rel).read_bytes()
        assert sha(raw76)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw76)
    prior76=json.loads((latest76/"frozen-inputs.json").read_text())
    for rel,h in prior76.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest76/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw76=gzip.decompress(z)
        assert len(raw76)==entry["bytes"] and sha(raw76)==entry["sha256"]==prev76["catalogue_sha256"]
        del raw76,z
    latest77=root/"cap-search"/"successor-20261213-c96-hall-token-reservation-77"
    prev77=json.loads((latest77/"unfixed-C96-core5-hall-token-reservation.receipt.json").read_text())
    assert json.loads((latest77/"results.json").read_text())==[prev77]
    assert (prev77["C"],prev77["shift"],prev77["sink"],prev77["core_id"],prev77["mask"],prev77["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev77["exact_upper_verified"] and not prev77["cap_full_replay"] and not prev77["formal_exclusion"]
    assert prev77["catalogue_sha256"]==prev76["catalogue_sha256"] and prev77["graph_sha256"]==prev76["graph_sha256"]
    z77=prev77["search"]
    assert z77["nodes"]==277743 and z77["max_physical_edges"]==40
    assert z77["reservation_removed"]==1000272 and z77["reservation_scans"]==2156179
    assert z77["matching_forced"]==311117 and z77["matching_removed"]==103466
    assert z77["inherited_removed"]==z77["inherited_restored"]==42397310
    assert z77["promoted_columns"]==z77["demoted_columns"]==411393
    tag_log77=z77["tag_trial_log"]
    assert len({t[0] for t in tag_log77})==len(tag_log77)==145
    assert not ({t[0] for t in tag_log77}&set(latest_outcomes76))
    assert sum(t[1] for t in tag_log77)==z77["nodes"]
    latest_outcomes77=dict(latest_outcomes76)
    latest_outcomes77.update({t:o for t,n,o in tag_log77})
    counts77=collections.Counter(latest_outcomes77.values())
    assert len(latest_outcomes77)==1467 and counts77["EXHAUSTED"]==543 and counts77["DEFERRED"]==916 and counts77["BUDGET"]==8
    assert sha((latest77/"guarded-runner.py").read_bytes())==prev77["source_sha256"]=="f7e32677ea166ed929cd21e5d8494bd12def3c06a0acf7ed55558780d016496c"
    assert sha((latest77/"secondary-row-dlx.cpp").read_bytes())==prev77["cpp_source_sha256"]=="c6593b41b6f554302dcdc667bb04cae991ebca6c5dbacdea05c100ecd6aecca5"
    assert sha((latest77/"unfixed-C96-core5-hall-token-reservation.model.json").read_bytes())==prev77["new_model_description_sha256"]
    control77=json.loads((latest77/"dependency-preflight.json").read_text())
    assert control77["actual_receipts"]==262 and len(control77["controls"])==482
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control77["controls"])
    for rel,h in json.loads((latest77/"MANIFEST.json").read_text()).items():
        raw77=(research/rel).read_bytes()
        assert sha(raw77)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw77)
    prior77=json.loads((latest77/"frozen-inputs.json").read_text())
    for rel,h in prior77.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest77/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw77=gzip.decompress(z)
        assert len(raw77)==entry["bytes"] and sha(raw77)==entry["sha256"]==prev77["catalogue_sha256"]
        del raw77,z
    # Reconcile the released generation 78 actual bytes and cumulative tag outcomes.
    latest78=root/"cap-search"/"successor-20261213-c96-degree-token-hall-78"
    prev78=json.loads((latest78/"unfixed-C96-core5-degree-token-hall.receipt.json").read_text())
    assert json.loads((latest78/"results.json").read_text())==[prev78]
    assert (prev78["C"],prev78["shift"],prev78["sink"],prev78["core_id"],prev78["mask"],prev78["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev78["exact_upper_verified"] and not prev78["cap_full_replay"] and not prev78["formal_exclusion"]
    assert prev78["catalogue_sha256"]==prev77["catalogue_sha256"] and prev78["graph_sha256"]==prev77["graph_sha256"]
    z78=prev78["search"]
    assert z78["nodes"]==162820 and z78["max_physical_edges"]==42
    assert z78["degree_hall_prunes"]==1748 and z78["degree_hall_reserved"]==679233
    assert z78["inherited_removed"]==z78["inherited_restored"] and z78["promoted_columns"]==z78["demoted_columns"]
    tag_log78=z78["tag_trial_log"]
    assert len({t[0] for t in tag_log78})==len(tag_log78)==85
    assert not ({t[0] for t in tag_log78}&set(latest_outcomes77))
    assert sum(t[1] for t in tag_log78)==z78["nodes"]
    latest_outcomes78=dict(latest_outcomes77)
    latest_outcomes78.update({t:o for t,n,o in tag_log78})
    counts78=collections.Counter(latest_outcomes78.values())
    assert len(latest_outcomes78)==1552 and counts78["EXHAUSTED"]==559 and counts78["DEFERRED"]==984 and counts78["BUDGET"]==9
    edge78=dict(z78["tag_edge_coverage"])
    deep78=dict(sorted(((t,edge78[t]) for t,n,o in tag_log78 if o!="EXHAUSTED"),key=lambda kv:(-kv[1],kv[0]))[:8])
    assert len(deep78)==8 and deep78[14060]==42
    assert sha((latest78/"guarded-runner.py").read_bytes())==prev78["source_sha256"]=="64f340e579a574bb6786ba4bcf1bf3350995d47c7f4a0cba89a9c6685dc08e46"
    assert sha((latest78/"secondary-row-dlx.cpp").read_bytes())==prev78["cpp_source_sha256"]=="3e8ff0c410e4fefc0c49c1c22d5d255effaf2c0ddab0f871ecd21ff8cb376bab"
    assert sha((latest78/"unfixed-C96-core5-degree-token-hall.model.json").read_bytes())==prev78["new_model_description_sha256"]
    control78=json.loads((latest78/"dependency-preflight.json").read_text())
    assert control78["actual_receipts"]==264 and len(control78["controls"])==512
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control78["controls"])
    for rel,h in json.loads((latest78/"MANIFEST.json").read_text()).items():
        raw78=(research/rel).read_bytes()
        assert sha(raw78)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw78)
    prior78=json.loads((latest78/"frozen-inputs.json").read_text())
    for rel,h in prior78.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest78/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw78=gzip.decompress(z)
        assert len(raw78)==entry["bytes"] and sha(raw78)==entry["sha256"]==prev78["catalogue_sha256"]
        del raw78,z
    # Reconcile generation 79, including its actual deep-search outcomes.
    latest79=root/"cap-search"/"successor-20261213-c96-adaptive-deep-79"
    prev79=json.loads((latest79/"unfixed-C96-core5-adaptive-deep.receipt.json").read_text())
    assert json.loads((latest79/"results.json").read_text())==[prev79]
    assert (prev79["C"],prev79["shift"],prev79["sink"],prev79["core_id"],prev79["mask"],prev79["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev79["exact_upper_verified"] and not prev79["cap_full_replay"] and not prev79["formal_exclusion"]
    assert prev79["catalogue_sha256"]==prev78["catalogue_sha256"] and prev79["graph_sha256"]==prev78["graph_sha256"]
    z79=prev79["search"]
    assert z79["nodes"]==303441 and z79["max_physical_edges"]==42
    assert z79["inherited_removed"]==z79["inherited_restored"] and z79["promoted_columns"]==z79["demoted_columns"]
    tag_log79=z79["tag_trial_log"]
    assert len({t[0] for t in tag_log79})==len(tag_log79)==123 and sum(t[1] for t in tag_log79)==z79["nodes"]
    assert ({t[0] for t in tag_log79}&set(latest_outcomes78))==set(deep78)
    latest_outcomes79=dict(latest_outcomes78)
    latest_outcomes79.update({t:o for t,n,o in tag_log79})
    counts79=collections.Counter(latest_outcomes79.values())
    assert len(latest_outcomes79)==1667 and counts79["EXHAUSTED"]==584
    assert sha((latest79/"guarded-runner.py").read_bytes())==prev79["source_sha256"]=="2711b8a496580e67f560b7658a41c3fb2b13eee234c4acb46bad84af98d72d4c"
    assert sha((latest79/"secondary-row-dlx.cpp").read_bytes())==prev79["cpp_source_sha256"]=="8d0309e76e4b9adae435b078c2bcddaf078d63437e03501c7a1295b35d0c1325"
    assert sha((latest79/"unfixed-C96-core5-adaptive-deep.model.json").read_bytes())==prev79["new_model_description_sha256"]
    control79=json.loads((latest79/"dependency-preflight.json").read_text())
    assert control79["actual_receipts"]==266 and len(control79["controls"])==512
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control79["controls"])
    for rel,h in json.loads((latest79/"MANIFEST.json").read_text()).items():
        raw79=(research/rel).read_bytes()
        assert sha(raw79)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw79)
    prior79=json.loads((latest79/"frozen-inputs.json").read_text())
    for rel,h in prior79.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest79/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw79=gzip.decompress(z)
        assert len(raw79)==entry["bytes"] and sha(raw79)==entry["sha256"]==prev79["catalogue_sha256"]
        del raw79,z
    # Reconcile actual generation 80 receipts and all pinned evidence.
    latest80=root/"cap-search"/"successor-20261213-c96-residual-rank-80"
    prev80=json.loads((latest80/"unfixed-C96-core5-residual-rank.receipt.json").read_text())
    assert json.loads((latest80/"results.json").read_text())==[prev80]
    assert (prev80["C"],prev80["shift"],prev80["sink"],prev80["core_id"],prev80["mask"],prev80["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev80["exact_upper_verified"] and not prev80["cap_full_replay"] and not prev80["formal_exclusion"]
    assert prev80["catalogue_sha256"]==prev79["catalogue_sha256"] and prev80["graph_sha256"]==prev79["graph_sha256"]
    z80=prev80["search"]
    assert z80["nodes"]==228923 and z80["max_physical_edges"]==38 and z80["rank_calls"]==197 and z80["rank_prunes"]==0
    assert z80["inherited_removed"]==z80["inherited_restored"] and z80["promoted_columns"]==z80["demoted_columns"]
    tag_log80=z80["tag_trial_log"]
    assert len({t[0] for t in tag_log80})==len(tag_log80)==118 and sum(t[1] for t in tag_log80)==z80["nodes"]
    assert not ({t[0] for t in tag_log80}&set(latest_outcomes79))
    latest_outcomes80=dict(latest_outcomes79)
    latest_outcomes80.update({t:o for t,n,o in tag_log80})
    counts80=collections.Counter(latest_outcomes80.values())
    assert len(latest_outcomes80)==1785 and counts80["EXHAUSTED"]==603
    assert sha((latest80/"guarded-runner.py").read_bytes())==prev80["source_sha256"]=="4b05a9ce2ba9dff08264f3a770170e898c7eb7b0a702eabc2cf93cb178a4d9ad"
    assert sha((latest80/"secondary-row-dlx.cpp").read_bytes())==prev80["cpp_source_sha256"]=="356374140678490e2dfe9e4c9f6fc1b9b6a165b6d16ac077cf80e1e14c7eec98"
    assert sha((latest80/"unfixed-C96-core5-residual-rank.model.json").read_bytes())==prev80["new_model_description_sha256"]
    control80=json.loads((latest80/"dependency-preflight.json").read_text())
    assert control80["actual_receipts"]==268 and len(control80["controls"])==542
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control80["controls"])
    for rel,h in json.loads((latest80/"MANIFEST.json").read_text()).items():
        raw80=(research/rel).read_bytes()
        assert sha(raw80)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw80)
    prior80=json.loads((latest80/"frozen-inputs.json").read_text())
    for rel,h in prior80.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest80/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw80=gzip.decompress(z)
        assert len(raw80)==entry["bytes"] and sha(raw80)==entry["sha256"]==prev80["catalogue_sha256"]
        del raw80,z
    # Reconcile actual generation 81 receipts, checked controls and immutable source.
    latest81=root/"cap-search"/"successor-20261213-c96-domain-rank-81"
    prev81=json.loads((latest81/"unfixed-C96-core5-domain-rank.receipt.json").read_text())
    assert json.loads((latest81/"results.json").read_text())==[prev81]
    assert (prev81["C"],prev81["shift"],prev81["sink"],prev81["core_id"],prev81["mask"],prev81["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev81["exact_upper_verified"] and not prev81["cap_full_replay"] and not prev81["formal_exclusion"]
    assert prev81["catalogue_sha256"]==prev80["catalogue_sha256"] and prev81["graph_sha256"]==prev80["graph_sha256"]
    z81=prev81["search"]
    assert z81["nodes"]==177989 and z81["max_physical_edges"]==41 and z81["local_rank_calls"]==128117 and z81["local_rank_prunes"]==3924
    assert z81["inherited_removed"]==z81["inherited_restored"] and z81["promoted_columns"]==z81["demoted_columns"]
    tag_log81=z81["tag_trial_log"]
    assert len({t[0] for t in tag_log81})==len(tag_log81)==91 and sum(t[1] for t in tag_log81)==z81["nodes"]
    assert not ({t[0] for t in tag_log81}&set(latest_outcomes80))
    latest_outcomes81=dict(latest_outcomes80)
    latest_outcomes81.update({t:o for t,n,o in tag_log81})
    counts81=collections.Counter(latest_outcomes81.values())
    assert len(latest_outcomes81)==1876 and counts81["EXHAUSTED"]==615
    assert sha((latest81/"guarded-runner.py").read_bytes())==prev81["source_sha256"]=="c1a7bbdd253dd39070f5d29d41c20074ea796dc24744d1214c9803afc6403c7c"
    assert sha((latest81/"secondary-row-dlx.cpp").read_bytes())==prev81["cpp_source_sha256"]=="f3dd86c1c08fc813710cf0a4ff1d5713562019696c063f316f3a2d03e0e741bd"
    assert sha((latest81/"unfixed-C96-core5-domain-rank.model.json").read_bytes())==prev81["new_model_description_sha256"]
    control81=json.loads((latest81/"dependency-preflight.json").read_text())
    assert control81["actual_receipts"]==270 and len(control81["controls"])==572
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control81["controls"])
    for rel,h in json.loads((latest81/"MANIFEST.json").read_text()).items():
        raw81=(research/rel).read_bytes()
        assert sha(raw81)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw81)
    prior81=json.loads((latest81/"frozen-inputs.json").read_text())
    for rel,h in prior81.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest81/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw81=gzip.decompress(z)
        assert len(raw81)==entry["bytes"] and sha(raw81)==entry["sha256"]==prev81["catalogue_sha256"]
        del raw81,z
    # Reconcile generation 82 from actual immutable candidate bytes.
    latest82=root/"cap-search"/"successor-20261213-c96-tight-rank-82"
    prev82=json.loads((latest82/"unfixed-C96-core5-tight-rank.receipt.json").read_text())
    assert json.loads((latest82/"results.json").read_text())==[prev82]
    assert (prev82["C"],prev82["shift"],prev82["sink"],prev82["core_id"],prev82["mask"],prev82["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev82["exact_upper_verified"] and not prev82["cap_full_replay"] and not prev82["formal_exclusion"]
    assert prev82["catalogue_sha256"]==prev81["catalogue_sha256"] and prev82["graph_sha256"]==prev81["graph_sha256"]
    z82=prev82["search"]
    assert (z82["nodes"],z82["max_physical_edges"],z82["tight_rank_checks"],z82["tight_rank_removed"],z82["tight_rank_prunes"],z82["local_rank_prunes"])==(171898,39,69747,12888,3094,1354)
    assert z82["inherited_removed"]==z82["inherited_restored"] and z82["promoted_columns"]==z82["demoted_columns"]
    tag_log82=z82["tag_trial_log"]
    assert len({t[0] for t in tag_log82})==len(tag_log82)==87 and sum(t[1] for t in tag_log82)==z82["nodes"]
    assert not ({t[0] for t in tag_log82}&set(latest_outcomes81))
    latest_outcomes82=dict(latest_outcomes81)
    latest_outcomes82.update({t:o for t,n,o in tag_log82})
    counts82=collections.Counter(latest_outcomes82.values())
    assert len(latest_outcomes82)==1963 and counts82["EXHAUSTED"]==628
    assert sha((latest82/"guarded-runner.py").read_bytes())==prev82["source_sha256"]=="fc1dbcd5f0b76c5a6878a666339eae2c25da9b56ecac6404465758212193d54e"
    assert sha((latest82/"secondary-row-dlx.cpp").read_bytes())==prev82["cpp_source_sha256"]=="6119dcfca90ebae06baec96f20adeb22f1f691c09a7fd064fe38c7d97e2403f5"
    assert sha((latest82/"unfixed-C96-core5-tight-rank.model.json").read_bytes())==prev82["new_model_description_sha256"]
    control82=json.loads((latest82/"dependency-preflight.json").read_text())
    assert control82["actual_receipts"]==272 and len(control82["controls"])==602
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control82["controls"])
    for rel,h in json.loads((latest82/"MANIFEST.json").read_text()).items():
        raw82=(research/rel).read_bytes()
        assert sha(raw82)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw82)
    prior82=json.loads((latest82/"frozen-inputs.json").read_text())
    for rel,h in prior82.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest82/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw82=gzip.decompress(z)
        assert len(raw82)==entry["bytes"] and sha(raw82)==entry["sha256"]==prev82["catalogue_sha256"]
        del raw82,z
    # Read exact generation 83 receipts and immutable predecessor files.
    latest83=root/"cap-search"/"successor-20261213-c96-rank-slack-83"
    prev83=json.loads((latest83/"unfixed-C96-core5-rank-slack.receipt.json").read_text())
    assert json.loads((latest83/"results.json").read_text())==[prev83]
    assert (prev83["C"],prev83["shift"],prev83["sink"],prev83["core_id"],prev83["mask"],prev83["status"])==(96,20,30,5,0,"BUDGET")
    assert not prev83["exact_upper_verified"] and not prev83["cap_full_replay"] and not prev83["formal_exclusion"]
    assert prev83["catalogue_sha256"]==prev82["catalogue_sha256"] and prev83["graph_sha256"]==prev82["graph_sha256"]
    z83=prev83["search"]
    assert (z83["nodes"],z83["max_physical_edges"],z83["slack_rank_removed"],z83["slack_rank_positive_removed"],z83["slack_rank_prunes"],z83["slack_rank_min_lifts"])==(182135,40,21731,8035,4150,1553)
    assert z83["inherited_removed"]==z83["inherited_restored"] and z83["promoted_columns"]==z83["demoted_columns"]
    tag_log83=z83["tag_trial_log"]
    assert len({t[0] for t in tag_log83})==len(tag_log83)==91 and sum(t[1] for t in tag_log83)==z83["nodes"]
    assert not ({t[0] for t in tag_log83}&set(latest_outcomes82))
    latest_outcomes83=dict(latest_outcomes82)
    latest_outcomes83.update({t:o for t,n,o in tag_log83})
    counts83=collections.Counter(latest_outcomes83.values())
    assert len(latest_outcomes83)==2054 and counts83["EXHAUSTED"]==632
    assert sha((latest83/"guarded-runner.py").read_bytes())==prev83["source_sha256"]=="7aecb9ca4ca429cbf11bed8163c5b7a7cf5014c86b069e64f3b1b44d9b00e033"
    assert sha((latest83/"secondary-row-dlx.cpp").read_bytes())==prev83["cpp_source_sha256"]=="b160ce708999b2346ba06fd46a6edebb40a5e92de45dfc651d12a9ddc96fe3cb"
    assert sha((latest83/"unfixed-C96-core5-rank-slack.model.json").read_bytes())==prev83["new_model_description_sha256"]
    control83=json.loads((latest83/"dependency-preflight.json").read_text())
    assert control83["actual_receipts"]==274 and len(control83["controls"])==632
    assert all(t["status"]==("FOUND" if t["expected"] else "EXHAUSTED") for t in control83["controls"])
    for rel,h in json.loads((latest83/"MANIFEST.json").read_text()).items():
        raw83=(research/rel).read_bytes()
        assert sha(raw83)==h and git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw83)
    prior83=json.loads((latest83/"frozen-inputs.json").read_text())
    for rel,h in prior83.items(): assert deps.get(rel)==h,("Previously reconciled frozen input changed",rel)
    for rel,entry in json.loads((latest83/"PACKED.json").read_text()).items():
        z=b"".join((research/q).read_bytes() for q in entry["parts"])
        assert sha(z)==entry["gzip_sha256"]
        raw83=gzip.decompress(z)
        assert len(raw83)==entry["bytes"] and sha(raw83)==entry["sha256"]==prev83["catalogue_sha256"]
        del raw83,z
    # Independently reproduce the immutable hosted read-only audit manifest.
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior76:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior75,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==260 and sum(t["prior_match"] for t in audit_rows)==258
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    assert audit_digest=="21cfe9bf8526f206a14fc42a3a32de4329fcb8ed4844ba6037fc2ad7e67e07b8"
    old_audit=json.loads((latest76/"receipt-reconciliation.json").read_text())
    assert old_audit["rows"]==audit_rows and old_audit["manifest_sha256"]==audit_digest
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior77:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior76,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==262 and sum(t["prior_match"] for t in audit_rows)==260
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    old_audit77=json.loads((latest77/"receipt-reconciliation.json").read_text())
    assert old_audit77["rows"]==audit_rows and old_audit77["manifest_sha256"]==audit_digest=="aca73ea53d8690b6573efe68fd953ebbad233b89ff8c6750c72c8f3a716e9828"
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior78:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior77,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==264 and sum(t["prior_match"] for t in audit_rows)==262
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    old_audit78=json.loads((latest78/"receipt-reconciliation.json").read_text())
    assert old_audit78["rows"]==audit_rows and old_audit78["manifest_sha256"]==audit_digest=="881a79f63bce91bf54f5cfda5393892583cbf26f6b48e9c8566e8b6b0fb353d6"
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior79:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior78,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==266 and sum(t["prior_match"] for t in audit_rows)==264
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    old_audit79=json.loads((latest79/"receipt-reconciliation.json").read_text())
    assert old_audit79["rows"]==audit_rows and old_audit79["manifest_sha256"]==audit_digest=="c05de41278ba4fdd6c437484ca97211ded240c122626936ae0223a5d6baab510"
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior80:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior79,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==268 and sum(t["prior_match"] for t in audit_rows)==266
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    old_audit80=json.loads((latest80/"receipt-reconciliation.json").read_text())
    assert old_audit80["rows"]==audit_rows and old_audit80["manifest_sha256"]==audit_digest=="f7ab25665b269d7d37a06208ec1eabdf281ca2f55130e52010919f6fc2a208d1"
    # Run 49164789959 failed before claim: replay generation 81 on its own
    # immutable frozen-input set, not the two additional generation 81 receipts.
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior81:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior80,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==270 and sum(t["prior_match"] for t in audit_rows)==268
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    old_audit81=json.loads((latest81/"receipt-reconciliation.json").read_text())
    # The generation 81 manifest covers the earlier 270 receipt files.
    prior_audit81=[t for t in audit_rows if t["path"] in prior81]
    assert old_audit81["rows"]==prior_audit81 and old_audit81["manifest_sha256"]==audit_digest=="1ea3dc43601fc598bb2f769f54d410810d2a1a52c294b3aba1d19428ea130109"
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior82:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior81,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==272 and sum(t["prior_match"] for t in audit_rows)==270
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    old_audit82=json.loads((latest82/"receipt-reconciliation.json").read_text())
    assert old_audit82["rows"]==audit_rows and old_audit82["manifest_sha256"]==audit_digest=="9929eadaf7ed72fa37e7414193f23d68268bae683d9a849f5cb230883431c2eb"
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        if rel not in prior83:continue
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior82,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==274 and sum(t["prior_match"] for t in audit_rows)==272
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    old_audit83=json.loads((latest83/"receipt-reconciliation.json").read_text())
    assert old_audit83["rows"]==audit_rows and old_audit83["manifest_sha256"]==audit_digest=="53627927e3d48ddb4c924f183fea04d293a1619278f4eb984df27ceb94174cfc"
    audit_rows=[]
    for rel,h in sorted(deps.items()):
        p=research/rel
        if not (p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json")):continue
        raw_a=p.read_bytes();v=json.loads(raw_a);rs=list(objects(v))
        audit_rows.append(dict(path=rel,blob=blob(raw_a),sha256=sha(raw_a),bytes=len(raw_a),prior_match=rel in prior83,statuses=dict(collections.Counter(str(t["status"]) for t in rs if "status" in t)),solvers=sorted({str(t["solver"]) for t in rs if "solver" in t})))
    assert len(audit_rows)==276 and sum(t["prior_match"] for t in audit_rows)==274
    audit_digest=sha(json.dumps(audit_rows,sort_keys=True).encode())
    solver_tag="C96 factorized exact cover with supported-row graphic-prefix union"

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
    assert actual_receipts==276,("Receipt census changed",actual_receipts)
    print("ACTUAL_RECEIPTS_RECONCILED="+str(actual_receipts),flush=True)
    import collections, fractions, itertools, math, random, functools, platform
    sys.path.insert(0,str(root/"cap-search"))
    import any_circuit_search as phys
    # Every actual receipt is reconciled before compiler preparation or claim.
    # Use the archived C++ dancing-links implementation, changing only the
    # header ring to distinguish required physical degree columns from
    # optional at-most-one pole columns. Secondary columns retain self links,
    # so cover/uncover still removes conflicting rows without adding an
    # obligation to use a nonempty row at every pole.
    oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),True)
    cpp=root/"cap-search/row-dlx/row_dlx.cpp"
    raw=cpp.read_bytes()
    assert git(research,"rev-parse",BASE+":"+str(cpp.relative_to(research))).stdout.strip()==blob(raw)=="f7c983b23552a9fd8637d382b069d507448f7211"
    assert deps[str(cpp.relative_to(research))]==sha(raw)
    csrc=raw.decode()
    def replace_cpp(a,b):
        global csrc
        assert csrc.count(a)==1,(a,csrc.count(a))
        csrc=csrc.replace(a,b,1)
    replace_cpp("Search(int ncols,int ncomp,", "Search(int nprimary,int ncols,int ncomp,")
    replace_cpp("        for(int c=0;c<=ncols;++c) a[c]={(c+ncols)%(ncols+1),(c+1)%(ncols+1),c,c,c,-1};",
                "        size_t total=ncols+1;\n        for(const auto& row:rows) total+=row.columns.size();\n        a.reserve(total);\n        for(int c=0;c<=ncols;++c) a[c]={c,c,c,c,c,-1};\n        for(int c=0;c<=nprimary;++c) { a[c].l=(c+nprimary)%(nprimary+1); a[c].r=(c+1)%(nprimary+1); }")
    replace_cpp("int ncols,ncomp,nrows;", "int nprimary,ncols,ncomp,nrows;")
    replace_cpp("if(!(in>>ncols>>ncomp>>nrows)||ncols<=0||ncomp<1||nrows<0)",
                "if(!(in>>nprimary>>ncols>>ncomp>>nrows)||nprimary<=0||nprimary>ncols||ncomp<1||nrows<0)")
    replace_cpp("Search(ncols,ncomp,rows,", "Search(nprimary,ncols,ncomp,rows,")
    replace_cpp("            for(int i=0,u,v;i<arcs;++i) {",
                "            if(std::none_of(row.columns.begin(),row.columns.end(),[&](int c){return c<nprimary;})) throw std::runtime_error(\"row has no primary column\");\n            for(int i=0,u,v;i<arcs;++i) {")
    # Two mandatory half columns select exactly one prefix and one suffix
    # at the dense pole. The midpoint-state equality restores full neutrality.
    # Ordinary rows have no tag; the two special half rows may be empty.
    replace_cpp("    std::vector<std::pair<int,int>> edges;\n};",
                "    std::vector<std::pair<int,int>> edges;\n    int half=-1, tag=-1;\n};")
    replace_cpp("    size_t max_depth=0;",
                "    size_t max_depth=0;\n    int tags[2]={-1,-1};")
    replace_cpp("        if (!a[0].r) {found=true; return;}",
                "        if (!a[0].r) {if ((tags[0]<0)!=(tags[1]<0)) return; found=true; return;}")
    replace_cpp("            int id=a[i].row; bool ok=true;",
                "            int id=a[i].row; const auto& row=rows[id]; int h=row.half;\n            if(h>=0 && (tags[h]>=0 || (tags[1-h]>=0 && tags[1-h]!=row.tag))) continue;\n            bool ok=true;")
    replace_cpp("                chosen.push_back(id);",
                "                if(h>=0) tags[h]=row.tag;\n                chosen.push_back(id);")
    replace_cpp("                chosen.pop_back();",
                "                chosen.pop_back();\n                if(h>=0) tags[h]=-1;")
    replace_cpp("if(!(in>>cols>>arcs)||cols<1||cols>ncols||arcs<1)",
                "if(!(in>>cols>>arcs>>row.half>>row.tag)||cols<1||cols>ncols||arcs<0||(row.half==-1?(row.tag!=-1||arcs<1):(row.half<0||row.half>1||row.tag<0)))")
    # Preserve the exact predecessor catalogue and row semantics. The extra
    # counts track only currently vertically linked rows; cover/uncover applies
    # the same inverse increments to each tagged count as to the total count.
    assert sha(csrc.encode())==prev60["cpp_source_sha256"]
    replace_cpp("    int tags[2]={-1,-1};", "    int tags[2]={-1,-1};\n    std::vector<int> tag_values, row_tag, half_counts, tagged_counts;\n    int tag_stride=0;\n    uint64_t filtered_column_evaluations=0, tag_zero_prunes=0;\n    size_t bucket(int c,int h) const {return 2*static_cast<size_t>(c)+h;}\n    void adjust(int j,int delta) {\n        int c=a[j].col, id=a[j].row;\n        count[c]+=delta;\n        int h=rows[id].half;\n        if(h>=0) {\n            size_t b=bucket(c,h);\n            half_counts[b]+=delta;\n            tagged_counts[b*tag_stride+row_tag[id]]+=delta;\n        }\n    }\n    bool tag_ok(int id) const {\n        int h=rows[id].half;\n        return h<0 || (tags[h]<0 && (tags[1-h]<0 || tags[1-h]==row_tag[id]));\n    }\n    int effective(int c) {\n        int n=count[c];\n        if(tags[0]>=0 || tags[1]>=0) {\n            ++filtered_column_evaluations;\n            for(int h=0;h<2;++h) {\n                size_t b=bucket(c,h);\n                if(tags[h]>=0) n-=half_counts[b];\n                else if(tags[1-h]>=0) n+=tagged_counts[b*tag_stride+tags[1-h]]-half_counts[b];\n            }\n        }\n        if(n<0 || n>count[c]) throw std::runtime_error(\"invalid filtered cardinality\");\n        if(rows.size()<100) {\n            int scan=0,total=0;\n            for(int j=a[c].d;j!=c;j=a[j].d) {++total; if(tag_ok(a[j].row)) ++scan;}\n            if(total!=count[c] || scan!=n) throw std::runtime_error(\"tag cardinality replay mismatch\");\n        }\n        return n;\n    }")
    replace_cpp("--count[a[j].col];", "adjust(j,-1);")
    replace_cpp("++count[a[j].col];", "adjust(j,1);")
    replace_cpp("        int c=a[0].r;\n        for(int j=a[c].r;j;j=a[j].r) if(count[j]<count[c]) c=j;\n        if (!count[c]) return;", "        int c=a[0].r, best=effective(c);\n        for(int j=a[c].r;j && best;j=a[j].r) {int k=effective(j); if(k<best) {c=j;best=k;}}\n        if(!best) {if(count[c]) ++tag_zero_prunes; return;}")
    replace_cpp("            if(h>=0 && (tags[h]>=0 || (tags[1-h]>=0 && tags[1-h]!=row.tag))) continue;", "            if(!tag_ok(id)) continue;")
    replace_cpp("if(h>=0) tags[h]=row.tag;", "if(h>=0) tags[h]=row_tag[id];")
    replace_cpp("        std::vector<int> order(rows.size());", "        for(const auto& row:rows) if(row.half>=0) tag_values.push_back(row.tag);\n        std::sort(tag_values.begin(),tag_values.end());\n        tag_values.erase(std::unique(tag_values.begin(),tag_values.end()),tag_values.end());\n        tag_stride=static_cast<int>(tag_values.size());\n        row_tag.assign(rows.size(),-1);\n        for(size_t id=0;id<rows.size();++id) if(rows[id].half>=0)\n            row_tag[id]=static_cast<int>(std::lower_bound(tag_values.begin(),tag_values.end(),rows[id].tag)-tag_values.begin());\n        half_counts.assign(2*static_cast<size_t>(ncols+1),0);\n        tagged_counts.assign(half_counts.size()*tag_stride,0);\n        std::vector<int> order(rows.size());")
    replace_cpp("a[c].u=j; ++count[c];", "a[c].u=j; adjust(j,1);")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"filtered_column_evaluations\\\":\"<<filtered_column_evaluations<<\",\\\"tag_zero_prunes\\\":\"<<tag_zero_prunes\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev61["cpp_source_sha256"]
    replace_cpp("#include <utility>", "#include <utility>\n#include <unordered_set>")
    replace_cpp("    size_t checkpoint() const {return history.size();}", "    size_t checkpoint() const {return history.size();}\n    void append_partition(std::string& out) const {\n        std::vector<int> canon(parent.size(),-1);\n        for(int i=0;i<static_cast<int>(parent.size());++i) {\n            int r=root(i);\n            if(canon[r]<0) canon[r]=i;\n            int label=canon[r];\n            out.append(reinterpret_cast<const char*>(&label),sizeof(label));\n        }\n    }")
    replace_cpp("    int tag_stride=0;", "    int tag_stride=0;\n    std::vector<unsigned char> covered;\n    std::unordered_set<std::string> failed;\n    uint64_t memo_hits=0, memo_inserts=0, cycle_lookahead_rows=0, cycle_zero_prunes=0;\n    std::string state_key() const {\n        std::string k(reinterpret_cast<const char*>(covered.data()),covered.size());\n        k.append(reinterpret_cast<const char*>(tags),sizeof(tags));\n        forest.append_partition(k);\n        return k;\n    }\n    void remember(const std::string& k) {\n        if(!k.empty() && !stopped && !found && failed.size()<150000)\n            if(failed.insert(k).second) ++memo_inserts;\n    }\n    bool viable(int id) {\n        if(!tag_ok(id)) return false;\n        ++cycle_lookahead_rows;\n        auto mark=forest.checkpoint();\n        bool ok=true;\n        for(auto [u,v]:rows[id].edges) if(!forest.join(u,v)) {ok=false; break;}\n        forest.rollback(mark);\n        return ok;\n    }\n    int cycle_count(int c) {\n        int n=0;\n        for(int j=a[c].d;j!=c;j=a[j].d) if(viable(a[j].row)) ++n;\n        return n;\n    }")
    replace_cpp("    void cover(int c) {\n        a[a[c].l].r=a[c].r;", "    void cover(int c) {\n        if(covered[c]) throw std::runtime_error(\"double cover\");\n        covered[c]=1;\n        a[a[c].l].r=a[c].r;")
    replace_cpp("        a[a[c].l].r=c; a[a[c].r].l=c;\n    }", "        a[a[c].l].r=c; a[a[c].r].l=c;\n        if(!covered[c]) throw std::runtime_error(\"double uncover\");\n        covered[c]=0;\n    }")
    replace_cpp("        int c=a[0].r, best=effective(c);\n        for(int j=a[c].r;j && best;j=a[j].r) {int k=effective(j); if(k<best) {c=j;best=k;}}\n        if(!best) {if(count[c]) ++tag_zero_prunes; return;}", "        std::string key;\n        if(chosen.size()>=2 || rows.size()<100) {\n            key=state_key();\n            if(failed.find(key)!=failed.end()) {++memo_hits; return;}\n        }\n        int c=a[0].r, best=effective(c);\n        for(int j=a[c].r;j && best;j=a[j].r) {int k=effective(j); if(k<best) {c=j;best=k;}}\n        if(!best) {if(count[c]) ++tag_zero_prunes; remember(key); return;}\n        // Exact cycle-compatible counts on narrow raw columns, upper bounds elsewhere.\n        for(int j=a[0].r;j;j=a[j].r) {\n            if(count[j]>32) continue;\n            int k=cycle_count(j);\n            if(k==0) {++cycle_zero_prunes;remember(key);return;}\n            if(k<best) {c=j;best=k;}\n        }")
    replace_cpp("        uncover(c);\n    }\npublic:", "        uncover(c);\n        remember(key);\n    }\npublic:")
    replace_cpp("        size_t total=ncols+1;\n        for(const auto& row:rows)", "        covered.assign(ncols+1,0);\n        failed.reserve(150000);\n        size_t total=ncols+1;\n        for(const auto& row:rows)")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"memo_hits\\\":\"<<memo_hits<<\",\\\"memo_inserts\\\":\"<<memo_inserts\n                 <<\",\\\"cycle_lookahead_rows\\\":\"<<cycle_lookahead_rows<<\",\\\"cycle_zero_prunes\\\":\"<<cycle_zero_prunes\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev62["cpp_source_sha256"]
    replace_cpp("    uint64_t filtered_column_evaluations=0, tag_zero_prunes=0;", "    // Necessary compatibility between two rows in a completion. A row can\n    // cover both queried columns itself; distinct rows must be disjoint,\n    // midpoint-compatible, and acyclic together with the current forest.\n    uint64_t pair_checks=0,pair_removed=0,pair_zero_prunes=0,pair_calls=0;\n    bool pair_ok(int x,int y) {\n        ++pair_checks;\n        if(x==y) return true;\n        const Row &r=rows[x],&s=rows[y];\n        if(r.half>=0 && s.half>=0 &&\n            (r.half==s.half || r.tag!=s.tag)) return false;\n        for(int c:r.columns)\n            if(std::find(s.columns.begin(),s.columns.end(),c)!=s.columns.end()) return false;\n        auto mark=forest.checkpoint();\n        bool ok=true;\n        for(auto [u,v]:r.edges) if(!forest.join(u,v)) {ok=false;break;}\n        if(ok) for(auto [u,v]:s.edges) if(!forest.join(u,v)) {ok=false;break;}\n        forest.rollback(mark);\n        return ok;\n    }\n    // Restricted arc consistency on at most four small uncovered primary\n    // domains. All retained rows are initially live and individually viable.\n    // Deletions are local to this search node and never mutate dancing links.\n    bool pair_filter(int &c,std::vector<int>& eligible) {\n        if(count[c]>16) return true;\n        ++pair_calls;\n        std::vector<int> cols;\n        for(int j=a[0].r;j;j=a[j].r)\n            if(j!=c && count[j]<=16) cols.push_back(j);\n        std::sort(cols.begin(),cols.end(),[&](int x,int y){\n            return count[x]!=count[y]?count[x]<count[y]:x<y;\n        });\n        if(cols.size()>3) cols.resize(3);\n        cols.insert(cols.begin(),c);\n        std::vector<std::vector<int>> domains(cols.size());\n        for(size_t k=0;k<cols.size();++k) {\n            int d=cols[k];\n            for(int j=a[d].d;j!=d;j=a[j].d)\n                if(viable(a[j].row)) domains[k].push_back(a[j].row);\n            if(domains[k].empty()) {++pair_zero_prunes;return false;}\n        }\n        bool changed=true;\n        while(changed) {\n            changed=false;\n            for(size_t k=0;k<domains.size();++k)\n                for(size_t l=0;l<domains.size();++l) if(k!=l) {\n                    auto &d=domains[k];const auto &other=domains[l];\n                    size_t old=d.size();\n                    d.erase(std::remove_if(d.begin(),d.end(),[&](int x){\n                        return std::none_of(other.begin(),other.end(),\n                                            [&](int y){return pair_ok(x,y);});\n                    }),d.end());\n                    pair_removed+=old-d.size();\n                    if(d.empty()) {++pair_zero_prunes;return false;}\n                    changed=changed||d.size()!=old;\n                }\n        }\n        size_t k=0;\n        for(size_t l=1;l<domains.size();++l)\n            if(domains[l].size()<domains[k].size()) k=l;\n        c=cols[k];eligible=std::move(domains[k]);\n        std::sort(eligible.begin(),eligible.end());\n        return true;\n    }\n    uint64_t filtered_column_evaluations=0, tag_zero_prunes=0;")
    replace_cpp("if(chosen.size()>=2 || rows.size()<100) {", "if(rows.size()<100) {")
    replace_cpp("if(count[j]>32) continue;", "if(count[j]>8) continue;")
    replace_cpp("        cover(c);\n        for(int i=a[c].d;i!=c;i=a[i].d) {", "        std::vector<int> eligible;\n        if(!pair_filter(c,eligible)) {remember(key);return;}\n        cover(c);\n        for(int i=a[c].d;i!=c;i=a[i].d) {")
    replace_cpp("            if(!tag_ok(id)) continue;\n            bool ok=true;", "            if(!eligible.empty() && !std::binary_search(eligible.begin(),eligible.end(),id)) continue;\n            if(!tag_ok(id)) continue;\n            bool ok=true;")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"pair_checks\\\":\"<<pair_checks<<\",\\\"pair_removed\\\":\"<<pair_removed\n                 <<\",\\\"pair_zero_prunes\\\":\"<<pair_zero_prunes<<\",\\\"pair_calls\\\":\"<<pair_calls\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev63["cpp_source_sha256"]
    replace_cpp("    uint64_t filtered_column_evaluations=0, tag_zero_prunes=0;", "    // A completion has a simultaneous supporting tuple for every selected domain.\n    // Enumerate local tuples with distinct rows covering disjoint columns, consistent\n    // half tags, and acyclic union in the current forest. A row may witness multiple\n    // domains but its physical edges are joined only once. On budget abort, retain\n    // the entire pair-filtered domain set: incomplete enumeration never prunes.\n    uint64_t joint_calls=0,joint_nodes=0,joint_removed=0,joint_zero_prunes=0,joint_budget=0;\n    bool joint_filter(std::vector<std::vector<int>>& domains) {\n        if(domains.size()<3 || std::any_of(domains.begin(),domains.end(),\n               [](const auto& d){return d.size()>8;})) return true;\n        ++joint_calls;\n        std::vector<std::vector<unsigned char>> support;\n        size_t pending=0;\n        for(const auto& d:domains) {support.emplace_back(d.size(),0); pending+=d.size();}\n        std::vector<size_t> pick(domains.size(),0);\n        std::vector<int> distinct;\n        uint64_t local=0;\n        bool interrupted=false;\n        auto rec=[&](auto&& self,size_t k)->void {\n            if(!pending || interrupted) return;\n            if(++local>512) {interrupted=true; return;}\n            if(k==domains.size()) {\n                for(size_t i=0;i<pick.size();++i)\n                    if(!support[i][pick[i]]) {support[i][pick[i]]=1; --pending;}\n                return;\n            }\n            for(size_t j=0;j<domains[k].size();++j) {\n                int id=domains[k][j]; const Row& r=rows[id];\n                pick[k]=j;\n                if(std::find(distinct.begin(),distinct.end(),id)!=distinct.end()) {\n                    self(self,k+1);\n                } else {\n                    bool ok=true;\n                    for(int old:distinct) {\n                        const Row& q=rows[old];\n                        if(r.half>=0 && q.half>=0 && (r.half==q.half || r.tag!=q.tag)) {ok=false;break;}\n                        for(int c:r.columns)\n                            if(std::find(q.columns.begin(),q.columns.end(),c)!=q.columns.end()) {ok=false;break;}\n                        if(!ok) break;\n                    }\n                    if(!ok) continue;\n                    auto mark=forest.checkpoint();\n                    for(auto [u,v]:r.edges) if(!forest.join(u,v)) {ok=false;break;}\n                    if(ok) {distinct.push_back(id); self(self,k+1); distinct.pop_back();}\n                    forest.rollback(mark);\n                }\n                if(!pending || interrupted) break;\n            }\n        };\n        auto original=forest.checkpoint();\n        rec(rec,0);\n        if(forest.checkpoint()!=original) throw std::runtime_error(\"joint rollback mismatch\");\n        joint_nodes+=local;\n        if(interrupted) {++joint_budget;return true;}\n        if(!pending) return true;\n        for(size_t i=0;i<domains.size();++i) {\n            auto& d=domains[i]; size_t out=0;\n            for(size_t j=0;j<d.size();++j) if(support[i][j]) d[out++]=d[j];\n            joint_removed+=d.size()-out;d.resize(out);\n            if(d.empty()) {++joint_zero_prunes;return false;}\n        }\n        return true;\n    }\n    uint64_t filtered_column_evaluations=0, tag_zero_prunes=0;")
    replace_cpp("        size_t k=0;\n        for(size_t l=1;l<domains.size();++l)", "        if(!joint_filter(domains)) return false;\n        size_t k=0;\n        for(size_t l=1;l<domains.size();++l)")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"joint_calls\\\":\"<<joint_calls<<\",\\\"joint_nodes\\\":\"<<joint_nodes\n                 <<\",\\\"joint_removed\\\":\"<<joint_removed<<\",\\\"joint_zero_prunes\\\":\"<<joint_zero_prunes<<\",\\\"joint_budget\\\":\"<<joint_budget\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev64["cpp_source_sha256"]
    replace_cpp("std::vector<int> count, chosen;", "std::vector<int> count, chosen, row_anchor;")
    replace_cpp("bool pair_filter(int &c,std::vector<int>& eligible) {", "bool pair_filter(int &c,std::vector<int>& eligible,std::vector<int>& discarded) {")
    replace_cpp("        bool changed=true;\n        while(changed) {", "        const auto original=domains;\n        bool changed=true;\n        while(changed) {")
    replace_cpp("        if(!joint_filter(domains)) return false;\n        size_t k=0;", "        if(!joint_filter(domains)) return false;\n        for(size_t k=0;k<domains.size();++k)\n            for(int id:original[k])\n                if(std::find(domains[k].begin(),domains[k].end(),id)==domains[k].end())\n                    discarded.push_back(id);\n        std::sort(discarded.begin(),discarded.end());\n        discarded.erase(std::unique(discarded.begin(),discarded.end()),discarded.end());\n        size_t k=0;")
    replace_cpp("    void cover(int c) {", "    // A row live in an uncovered primary column has every node live.\n    // Remove every node and undo in reverse order after descendant covers.\n    uint64_t inherited_removed=0,inherited_restored=0;\n    void hide_row(int id) {\n        int first=row_anchor.at(id),j=first;\n        if(first<0) throw std::runtime_error(\"missing row anchor\");\n        do {\n            if(covered[a[j].col] || a[a[j].u].d!=j || a[a[j].d].u!=j)\n                throw std::runtime_error(\"attempted to hide non-live row\");\n            a[a[j].u].d=a[j].d; a[a[j].d].u=a[j].u; adjust(j,-1);\n            j=a[j].r;\n        } while(j!=first);\n        ++inherited_removed;\n    }\n    void restore_row(int id) {\n        int first=row_anchor.at(id),j=a[first].l;\n        for(;;) {\n            if(covered[a[j].col] || a[a[j].u].d!=a[j].d || a[a[j].d].u!=a[j].u)\n                throw std::runtime_error(\"invalid inherited-row rollback\");\n            adjust(j,1); a[a[j].u].d=j; a[a[j].d].u=j;\n            if(j==first) break;\n            j=a[j].l;\n        }\n        ++inherited_restored;\n    }\n    void cover(int c) {")
    replace_cpp("        std::vector<int> eligible;\n        if(!pair_filter(c,eligible)) {remember(key);return;}\n        cover(c);", "        std::vector<int> eligible,discarded;\n        if(!pair_filter(c,eligible,discarded)) {remember(key);return;}\n        for(int id:discarded) hide_row(id);\n        cover(c);")
    replace_cpp("        uncover(c);\n        remember(key);", "        uncover(c);\n        for(auto it=discarded.rbegin();it!=discarded.rend();++it) restore_row(*it);\n        remember(key);")
    replace_cpp("        for(int id:order) {", "        row_anchor.assign(rows.size(),-1);\n        for(int id:order) {")
    replace_cpp("            }\n        }\n    }\n    void run() {", "            }\n            row_anchor[id]=first;\n        }\n    }\n    void run() {")
    replace_cpp("        started=Clock::now();visit();", "        started=Clock::now();visit();\n        if(!found && inherited_removed!=inherited_restored) throw std::runtime_error(\"incomplete inherited rollback\");")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"inherited_removed\\\":\"<<inherited_removed<<\",\\\"inherited_restored\\\":\"<<inherited_restored\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev65["cpp_source_sha256"]
    replace_cpp("    bool pair_filter(int &c,std::vector<int>& eligible,std::vector<int>& discarded) {", "    uint64_t intersection_hits=0;\n    bool pair_filter(int &c,std::vector<int>& eligible,std::vector<int>& discarded) {")
    replace_cpp("        std::sort(discarded.begin(),discarded.end());", "        // Every completion chooses one surviving row for each mandatory domain.\n        // If every survivor covers d, a row covering d without covering that\n        // mandatory column cannot coexist with any completion. This holds for\n        // both primary and secondary d. Only scan bounded raw columns; skip\n        // larger columns without drawing a conclusion.\n        for(size_t k=0;k<domains.size();++k) {\n            std::vector<int> shared=rows[domains[k][0]].columns;\n            for(int id:domains[k]) {\n                const auto& cs=rows[id].columns;\n                shared.erase(std::remove_if(shared.begin(),shared.end(),[&](int d){\n                    return std::find(cs.begin(),cs.end(),d)==cs.end();\n                }),shared.end());\n            }\n            for(int d:shared) {\n                int h=d+1;\n                if(h==cols[k] || count[h]>256) continue;\n                for(int j=a[h].d;j!=h;j=a[j].d) {\n                    int id=a[j].row; const auto& cs=rows[id].columns;\n                    if(std::find(cs.begin(),cs.end(),cols[k]-1)==cs.end()) {\n                        discarded.push_back(id); ++intersection_hits;\n                    }\n                }\n            }\n        }\n        std::sort(discarded.begin(),discarded.end());")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"intersection_hits\\\":\"<<intersection_hits\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev66["cpp_source_sha256"]
    replace_cpp("    uint64_t intersection_hits=0;", "    uint64_t intersection_hits=0, joint_implication_hits=0;")
    replace_cpp("        if(!joint_filter(domains)) return false;", "        std::vector<int> forced;\n        if(!joint_filter(domains,cols,forced)) return false;\n        // Each complete local tuple occupies every forced column. A row\n        // outside all queried domains cannot occupy one of these columns:\n        // it would conflict with a row of every possible supporting tuple.\n        for(int d:forced) {\n            int h=d+1;\n            if(count[h]>256) continue;\n            for(int j=a[h].d;j!=h;j=a[j].d) {\n                int id=a[j].row; const auto& cs=rows[id].columns;\n                if(std::none_of(cols.begin(),cols.end(),[&](int p){\n                    return std::find(cs.begin(),cs.end(),p-1)!=cs.end();\n                })) {discarded.push_back(id); ++joint_implication_hits;}\n            }\n        }")
    replace_cpp("bool joint_filter(std::vector<std::vector<int>>& domains) {", "bool joint_filter(std::vector<std::vector<int>>& domains,const std::vector<int>& cols,std::vector<int>& forced) {")
    replace_cpp("        bool interrupted=false;\n        auto rec=", "        bool interrupted=false, first_tuple=true;\n        auto rec=")
    replace_cpp("            if(!pending || interrupted) return;", "            if((!pending && !first_tuple && forced.empty()) || interrupted) return;")
    replace_cpp("            if(k==domains.size()) {\n                for(size_t i=0;i<pick.size();++i)", "            if(k==domains.size()) {\n                // Intersect the unions of occupied non-domain columns of\n                // every fully compatible local tuple. The query columns\n                // themselves are trivially occupied and need not be stored.\n                if(first_tuple || !forced.empty()) {\n                    std::vector<int> occupied;\n                    for(int id:distinct) for(int d:rows[id].columns)\n                        if(std::find(cols.begin(),cols.end(),d+1)==cols.end())\n                            occupied.push_back(d);\n                    std::sort(occupied.begin(),occupied.end());\n                    occupied.erase(std::unique(occupied.begin(),occupied.end()),occupied.end());\n                    if(first_tuple) {forced=std::move(occupied); first_tuple=false;}\n                    else forced.erase(std::remove_if(forced.begin(),forced.end(),[&](int d){\n                        return !std::binary_search(occupied.begin(),occupied.end(),d);\n                    }),forced.end());\n                }\n                for(size_t i=0;i<pick.size();++i)")
    replace_cpp("                if(!pending || interrupted) break;", "                if((!pending && !first_tuple && forced.empty()) || interrupted) break;")
    replace_cpp("        if(interrupted) {++joint_budget;return true;}", "        if(interrupted) {forced.clear();++joint_budget;return true;}")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"joint_implication_hits\\\":\"<<joint_implication_hits\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev67["cpp_source_sha256"]
    replace_cpp("    uint64_t intersection_hits=0, joint_implication_hits=0;", "    uint64_t intersection_hits=0, joint_implication_hits=0;\n    uint64_t promoted_columns=0, demoted_columns=0, closure_rounds=0, closure_zero_prunes=0;\n    // In the current subtree a proven compulsory secondary column is an\n    // ordinary primary exact-one obligation. Insert it into the header ring.\n    // Demote in reverse order only after uncovering all descendant choices.\n    bool promote(int h) {\n        if(covered[h]) throw std::runtime_error(\"promoting covered column\");\n        if(a[h].l!=h || a[h].r!=h) return false;\n        int p=a[0].l;\n        a[h].l=p; a[h].r=0; a[p].r=h; a[0].l=h;\n        ++promoted_columns;\n        return true;\n    }\n    void demote(int h) {\n        if(covered[h] || a[h].l==h || a[h].r==h)\n            throw std::runtime_error(\"bad mandatory-column rollback\");\n        a[a[h].l].r=a[h].r; a[a[h].r].l=a[h].l;\n        a[h].l=a[h].r=h;\n        ++demoted_columns;\n    }")
    replace_cpp("bool pair_filter(int &c,std::vector<int>& eligible,std::vector<int>& discarded) {", "bool pair_filter(int &c,std::vector<int>& eligible,std::vector<int>& discarded,std::vector<int>& required) {")
    replace_cpp("            if(count[h]>256) continue;\n            for(int j=a[h].d;", "            if(count[h]>256) continue;\n            required.push_back(h);\n            for(int j=a[h].d;")
    replace_cpp("                if(h==cols[k] || count[h]>256) continue;\n                for(int j=a[h].d;", "                if(h==cols[k] || count[h]>256) continue;\n                required.push_back(h);\n                for(int j=a[h].d;")
    replace_cpp("        int c=a[0].r, best=effective(c);\n        for(int j=a[c].r;j && best;j=a[j].r) {int k=effective(j); if(k<best) {c=j;best=k;}}\n        if(!best) {if(count[c]) ++tag_zero_prunes; remember(key); return;}\n        // Exact cycle-compatible counts on narrow raw columns, upper bounds elsewhere.\n        for(int j=a[0].r;j;j=a[j].r) {\n            if(count[j]>8) continue;\n            int k=cycle_count(j);\n            if(k==0) {++cycle_zero_prunes;remember(key);return;}\n            if(k<best) {c=j;best=k;}\n        }\n        std::vector<int> eligible,discarded;\n        if(!pair_filter(c,eligible,discarded)) {remember(key);return;}\n        for(int id:discarded) hide_row(id);\n        cover(c);", "        int c=0;\n        std::vector<int> eligible,hidden,promoted;\n        auto rollback_local=[&]() {\n            for(auto it=hidden.rbegin();it!=hidden.rend();++it) restore_row(*it);\n            for(auto it=promoted.rbegin();it!=promoted.rend();++it) demote(*it);\n        };\n        // Each deletion/promotion follows from all completions of the current\n        // state. Three rounds expose newly narrow mandatory columns without\n        // unbounded work. Stopping the closure early simply loses deductions.\n        for(int round=0;round<3;++round) {\n            ++closure_rounds;\n            c=a[0].r; int best=effective(c);\n            for(int j=a[c].r;j && best;j=a[j].r) {int k=effective(j); if(k<best) {c=j;best=k;}}\n            if(!best) {\n                if(count[c]) ++tag_zero_prunes;\n                if(round) ++closure_zero_prunes;\n                rollback_local();remember(key);return;\n            }\n            for(int j=a[0].r;j;j=a[j].r) {\n                if(count[j]>8) continue;\n                int k=cycle_count(j);\n                if(!k) {\n                    ++cycle_zero_prunes;if(round) ++closure_zero_prunes;\n                    rollback_local();remember(key);return;\n                }\n                if(k<best) {c=j;best=k;}\n            }\n            std::vector<int> discarded,required;\n            eligible.clear();\n            if(!pair_filter(c,eligible,discarded,required)) {\n                if(round) ++closure_zero_prunes;\n                rollback_local();remember(key);return;\n            }\n            for(int id:discarded) {hide_row(id);hidden.push_back(id);}\n            bool added=false;\n            for(int h:required) if(promote(h)) {promoted.push_back(h);added=true;}\n            if(discarded.empty() && !added) break;\n        }\n        // A just-promoted column may be the narrowest one after the final\n        // round. Its live rows already inherit every proven local deletion.\n        int best=effective(c);\n        for(int j=a[0].r;j;j=a[j].r) {\n            int k=effective(j);\n            if(k<best) {c=j;best=k;eligible.clear();}\n        }\n        if(!best) {++closure_zero_prunes;rollback_local();remember(key);return;}\n        cover(c);")
    replace_cpp("        for(auto it=discarded.rbegin();it!=discarded.rend();++it) restore_row(*it);\n        remember(key);", "        rollback_local();\n        remember(key);")
    replace_cpp("        if(!found && inherited_removed!=inherited_restored) throw std::runtime_error(\"incomplete inherited rollback\");", "        if(!found && (inherited_removed!=inherited_restored || promoted_columns!=demoted_columns)) throw std::runtime_error(\"incomplete inherited or promotion rollback\");")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"promoted_columns\\\":\"<<promoted_columns<<\",\\\"demoted_columns\\\":\"<<demoted_columns<<\",\\\"closure_rounds\\\":\"<<closure_rounds<<\",\\\"closure_zero_prunes\\\":\"<<closure_zero_prunes\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev68["cpp_source_sha256"]
    replace_cpp("    int tag_stride=0;", "    int tag_stride=0;\n    int half_anchor[2]={0,0}, common_tags=0, initial_common_tags=0, original_primary=0;\n    uint64_t midpoint_zero_prunes=0, midpoint_hidden_rows=0, midpoint_scans=0, promoted_branch_nodes=0;")
    replace_cpp("            tagged_counts[b*tag_stride+row_tag[id]]+=delta;", "            size_t ix=b*tag_stride+row_tag[id];\n            int old=tagged_counts[ix], next=old+delta;\n            if(half_anchor[h]==c && half_anchor[1-h] && ((old>0)!=(next>0))) {\n                size_t other=bucket(half_anchor[1-h],1-h)*tag_stride+row_tag[id];\n                if(tagged_counts[other]>0) common_tags+=(next>0?1:-1);\n            }\n            tagged_counts[ix]=next;")
    replace_cpp("    void cover(int c) {", "    // Both anchors are original mandatory columns whose live rows all\n    // belong to their respective half. Thus every completion must choose\n    // one row from each anchor, with a shared midpoint tag.\n    bool prune_midpoint(std::vector<int>& hidden) {\n        if(!half_anchor[0] || !half_anchor[1] || tags[0]>=0 || tags[1]>=0 ||\n           covered[half_anchor[0]] || covered[half_anchor[1]]) return true;\n        if(rows.size()<100) {\n            int exact=0;\n            for(int t=0;t<tag_stride;++t)\n                if(tagged_counts[bucket(half_anchor[0],0)*tag_stride+t]>0 &&\n                   tagged_counts[bucket(half_anchor[1],1)*tag_stride+t]>0) ++exact;\n            if(exact!=common_tags) throw std::runtime_error(\"midpoint support rollback mismatch\");\n        }\n        if(!common_tags) {++midpoint_zero_prunes;return false;}\n        for(int h=0;h<2;++h) {\n            int c=half_anchor[h];\n            if(count[c]>128) continue;\n            std::vector<int> drop;\n            for(int j=a[c].d;j!=c;j=a[j].d) {\n                int id=a[j].row;\n                ++midpoint_scans;\n                if(rows[id].half!=h) throw std::runtime_error(\"nonexclusive midpoint anchor\");\n                if(!tagged_counts[bucket(half_anchor[1-h],1-h)*tag_stride+row_tag[id]]) drop.push_back(id);\n            }\n            for(int id:drop) {hide_row(id);hidden.push_back(id);++midpoint_hidden_rows;}\n        }\n        return true;\n    }\n    void cover(int c) {")
    replace_cpp("            ++closure_rounds;\n            c=a[0].r;", "            ++closure_rounds;\n            if(!prune_midpoint(hidden)) {rollback_local();remember(key);return;}\n            c=a[0].r;")
    replace_cpp("        cover(c);\n        for(int i=a[c].d;", "        if(c>original_primary) ++promoted_branch_nodes;\n        cover(c);\n        for(int i=a[c].d;")
    replace_cpp("            row_anchor[id]=first;\n        }\n    }", "            row_anchor[id]=first;\n        }\n        original_primary=nprimary;\n        for(int h=0;h<2;++h)\n            for(int c=1;c<=nprimary;++c)\n                if(count[c]>0 && half_counts[bucket(c,h)]==count[c]) {half_anchor[h]=c;break;}\n        if(half_anchor[0] && half_anchor[1])\n            for(int t=0;t<tag_stride;++t)\n                if(tagged_counts[bucket(half_anchor[0],0)*tag_stride+t]>0 &&\n                   tagged_counts[bucket(half_anchor[1],1)*tag_stride+t]>0) ++common_tags;\n        initial_common_tags=common_tags;\n    }")
    replace_cpp("        const char* status=found?", "        if(!found && common_tags!=initial_common_tags) throw std::runtime_error(\"incomplete midpoint rollback\");\n        const char* status=found?")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth", "                 <<\",\\\"midpoint_anchor0\\\":\"<<half_anchor[0]<<\",\\\"midpoint_anchor1\\\":\"<<half_anchor[1]\n                 <<\",\\\"initial_common_tags\\\":\"<<initial_common_tags<<\",\\\"midpoint_zero_prunes\\\":\"<<midpoint_zero_prunes\n                 <<\",\\\"midpoint_hidden_rows\\\":\"<<midpoint_hidden_rows<<\",\\\"midpoint_scans\\\":\"<<midpoint_scans\n                 <<\",\\\"promoted_branch_nodes\\\":\"<<promoted_branch_nodes\n                 <<\",\\\"max_depth\\\":\"<<max_depth")
    assert sha(csrc.encode())==prev69["cpp_source_sha256"]
    # Partition the root by exact midpoint tags, scheduling low pair-count tags first.
    replace_cpp("    int tag_stride=0;", "    int tag_stride=0;\n    // A forced tag represents one disjoint root partition, not a chosen row.\n    int forced_tag=-1;\n    uint64_t tag_slice_limit=0;\n    bool tag_slice_hit=false;\n    struct TagTrial {int tag; uint64_t nodes; int outcome;};\n    std::vector<TagTrial> tag_trials;")
    replace_cpp("        k.append(reinterpret_cast<const char*>(tags),sizeof(tags));", "        k.append(reinterpret_cast<const char*>(tags),sizeof(tags));\n        k.append(reinterpret_cast<const char*>(&forced_tag),sizeof(forced_tag));")
    replace_cpp("        return h<0 || (tags[h]<0 && (tags[1-h]<0 || tags[1-h]==row_tag[id]));", "        return h<0 || (tags[h]<0 && (forced_tag<0 || forced_tag==row_tag[id]) && (tags[1-h]<0 || tags[1-h]==row_tag[id]));")
    replace_cpp("        if(tags[0]>=0 || tags[1]>=0) {", "        if(forced_tag>=0 || tags[0]>=0 || tags[1]>=0) {")
    replace_cpp("                else if(tags[1-h]>=0) n+=tagged_counts[b*tag_stride+tags[1-h]]-half_counts[b];", "                else if(tags[1-h]>=0 || forced_tag>=0) n+=tagged_counts[b*tag_stride+(tags[1-h]>=0?tags[1-h]:forced_tag)]-half_counts[b];")
    replace_cpp("        if(!common_tags) {++midpoint_zero_prunes;return false;}", "        if(forced_tag>=0) {\n            for(int h=0;h<2;++h) if(!tagged_counts[bucket(half_anchor[h],h)*tag_stride+forced_tag]) {++midpoint_zero_prunes;return false;}\n            return true;\n        }\n        if(!common_tags) {++midpoint_zero_prunes;return false;}")
    replace_cpp("        if ((limit && nodes>=limit) || elapsed()>=seconds) {stopped=true; return;}", "        if ((limit && nodes>=limit) || elapsed()>=seconds) {stopped=true; return;}\n        if(tag_slice_limit && nodes>=tag_slice_limit) {stopped=true;tag_slice_hit=true;return;}")
    replace_cpp("        started=Clock::now();visit();", "        started=Clock::now();\n        // The two exclusive original anchors force both halves to occur.\n        // Hence the common midpoint tag partitions every complete cover once.\n        // Without both anchors or with fewer than two common tags, use the\n        // original search. Small fixtures use a one-node slice to test rollback.\n        if(common_tags<2) visit();\n        else {\n            std::vector<int> schedule,deferred;\n            auto product=[&](int t) {\n                return static_cast<uint64_t>(tagged_counts[bucket(half_anchor[0],0)*tag_stride+t])*\n                       static_cast<uint64_t>(tagged_counts[bucket(half_anchor[1],1)*tag_stride+t]);\n            };\n            for(int t=0;t<tag_stride;++t) if(product(t)>0) schedule.push_back(t);\n            if(schedule.size()!=static_cast<size_t>(common_tags)) throw std::runtime_error(\"bad root tag partition\");\n            std::sort(schedule.begin(),schedule.end(),[&](int x,int y) {\n                auto a=product(x),b=product(y);return a!=b?a<b:x<y;\n            });\n            const uint64_t slice=rows.size()<100?1:1024;\n            auto attempt=[&](int t,uint64_t quota) {\n                forced_tag=t;\n                tag_slice_hit=false;\n                tag_slice_limit=quota?nodes+quota:0;\n                uint64_t before=nodes;\n                visit();\n                tag_trials.push_back({tag_values[t],nodes-before,found?1:(stopped?(tag_slice_hit?2:3):0)});\n                if(found) return;\n                if(!chosen.empty() || forest.checkpoint()!=0 || tags[0]>=0 || tags[1]>=0 ||\n                   std::any_of(covered.begin(),covered.end(),[](unsigned char x){return x!=0;}) ||\n                   inherited_removed!=inherited_restored || promoted_columns!=demoted_columns ||\n                   common_tags!=initial_common_tags)\n                    throw std::runtime_error(\"root tag rollback mismatch\");\n                if(tag_slice_hit) {deferred.push_back(t);stopped=false;}\n            };\n            // First visit rare tags with a finite node slice. A deferred tag\n            // is not exhausted; if the first pass finishes, revisit each\n            // deferred tag without a local slice. Global budget always wins.\n            for(int t:schedule) {attempt(t,slice);if(found || stopped) break;}\n            if(!found && !stopped)\n                for(int t:deferred) {attempt(t,0);if(found || stopped) break;}\n            forced_tag=-1;tag_slice_limit=0;\n        }")
    replace_cpp("        std::cout<<\"]}\\n\";", "        std::cout<<\"],\\\"tag_trial_log\\\":[\";\n        for(size_t k=0;k<tag_trials.size();++k) {\n            if(k) std::cout<<',';\n            const auto& t=tag_trials[k];\n            const char* label=t.outcome==1?\"FOUND\":(t.outcome==2?\"DEFERRED\":(t.outcome==3?\"BUDGET\":\"EXHAUSTED\"));\n            std::cout<<'['<<t.tag<<','<<t.nodes<<\",\\\"\"<<label<<\"\\\"]\";\n        }\n        std::cout<<\"]}\\n\";")
    assert sha(csrc.encode())==prev70["cpp_source_sha256"]
    # The previously tried tags are not excluded. Prefer unvisited tags, then
    # budget-deferred/interrupted tags, then diagnostic exhausted tags. Within
    # each group, favor the maximum possible edge count of the two halves.
    # This is an ordering heuristic; maxima need not be simultaneously feasible.
    prior_order="            std::sort(schedule.begin(),schedule.end(),[&](int x,int y) {\n                auto a=product(x),b=product(y);return a!=b?a<b:x<y;\n            });\n            const uint64_t slice=rows.size()<100?1:1024;"
    new_order="            // Historical outcomes are search-order metadata only, never cuts.\n            const std::set<int> attempted={ATTEMPTED_TAGS};\n            const std::set<int> exhausted={EXHAUSTED_TAGS};\n            auto rank=[&](int t) {int v=tag_values[t];return attempted.count(v)?(exhausted.count(v)?2:1):0;};\n            std::vector<int> max_half(2*tag_stride,0);\n            for(size_t id=0;id<rows.size();++id) if(rows[id].half>=0) {\n                int k=rows[id].half*tag_stride+row_tag[id];\n                max_half[k]=std::max(max_half[k],static_cast<int>(rows[id].edges.size()));\n            }\n            auto span=[&](int t){return max_half[t]+max_half[tag_stride+t];};\n            std::sort(schedule.begin(),schedule.end(),[&](int x,int y) {\n                if(rank(x)!=rank(y)) return rank(x)<rank(y);\n                if(span(x)!=span(y)) return span(x)>span(y);\n                auto a=product(x),b=product(y);return a!=b?a<b:x<y;\n            });\n            const uint64_t slice=rows.size()<100?1:4096;"
    new_order=new_order.replace("ATTEMPTED_TAGS",",".join(map(str,attempted_tags))).replace("EXHAUSTED_TAGS",",".join(map(str,exhausted_tags)))
    replace_cpp(prior_order,new_order)
    replace_cpp("    std::vector<TagTrial> tag_trials;","    std::vector<TagTrial> tag_trials;\n    uint64_t root_pair_checks=0,root_pair_domains=0,root_compatible_pairs=0,root_pair_empty_tags=0;\n    uint64_t root_pair_unsupported_rows=0,root_pair_applied=0,root_pair_restored=0;")
    replace_cpp("            std::vector<int> max_half(2*tag_stride,0);","            // At the root both original exclusive anchors are compulsory.\n            // Every solution uses one row from each with the same tag, disjoint\n            // columns and an acyclic physical union. Completely enumerate\n            // each Cartesian product before dropping any unsupported row.\n            // Incomplete enumeration supplies neither a score nor a deletion.\n            const uint64_t no_score=~uint64_t(0);\n            std::vector<std::vector<int>> left(tag_stride),right(tag_stride),root_drop(tag_stride);\n            std::vector<uint64_t> root_pairs(tag_stride,no_score);\n            for(int h=0;h<2;++h) {\n                int c=half_anchor[h];\n                auto &dest=h?right:left;\n                for(int j=a[c].d;j!=c;j=a[j].d) {\n                    int id=a[j].row;\n                    if(rows[id].half!=h) throw std::runtime_error(\"nonexclusive root half anchor\");\n                    dest[row_tag[id]].push_back(id);\n                }\n            }\n            for(int t:schedule) {\n                const auto &L=left[t],&R=right[t];\n                if(static_cast<uint64_t>(L.size())*R.size()!=product(t))\n                    throw std::runtime_error(\"root pair catalogue count mismatch\");\n                if(elapsed()>=seconds || root_pair_checks+product(t)>2000000) continue;\n                std::vector<unsigned char> aok(L.size(),0),bok(R.size(),0);\n                uint64_t good=0;\n                bool aborted=false;\n                for(size_t i=0;i<L.size() && !aborted;++i)\n                    for(size_t j=0;j<R.size();++j) {\n                        if((root_pair_checks%1024==0) && elapsed()>=seconds) {aborted=true;break;}\n                        ++root_pair_checks;\n                        if(pair_ok(L[i],R[j])) {aok[i]=bok[j]=1;++good;}\n                    }\n                if(forest.checkpoint()!=0) throw std::runtime_error(\"root pair forest rollback mismatch\");\n                if(aborted) continue;\n                root_pairs[t]=good;\n                ++root_pair_domains; root_compatible_pairs+=good;\n                if(!good) ++root_pair_empty_tags;\n                for(size_t i=0;i<L.size();++i) if(!aok[i]) root_drop[t].push_back(L[i]);\n                for(size_t j=0;j<R.size();++j) if(!bok[j]) root_drop[t].push_back(R[j]);\n                root_pair_unsupported_rows+=root_drop[t].size();\n            }\n            std::vector<int> max_half(2*tag_stride,0);")
    replace_cpp("                if(rank(x)!=rank(y)) return rank(x)<rank(y);\n                if(span(x)!=span(y)) return span(x)>span(y);","                if(rank(x)!=rank(y)) return rank(x)<rank(y);\n                // Preserve legacy fixture order. For the actual catalogue\n                // prefer fewer compatible pairs over optimistic half maxima.\n                if(rows.size()>=100) {\n                    if(root_pairs[x]!=root_pairs[y]) return root_pairs[x]<root_pairs[y];\n                    if(product(x)!=product(y)) return product(x)<product(y);\n                }\n                if(span(x)!=span(y)) return span(x)>span(y);")
    replace_cpp("            const uint64_t slice=rows.size()<100?1:4096;","            const uint64_t slice=rows.size()<100?1:1024;")
    replace_cpp("                uint64_t before=nodes;\n                visit();","                uint64_t before=nodes;\n                for(int id:root_drop[t]) {hide_row(id);++root_pair_applied;}\n                visit();")
    replace_cpp("                if(found) return;\n                if(!chosen.empty() || forest.checkpoint()!=0 || tags[0]>=0 || tags[1]>=0 ||","                if(found) return;\n                for(auto it=root_drop[t].rbegin();it!=root_drop[t].rend();++it) {\n                    restore_row(*it);++root_pair_restored;\n                }\n                if(root_pair_applied!=root_pair_restored) throw std::runtime_error(\"root half support rollback mismatch\");\n                if(!chosen.empty() || forest.checkpoint()!=0 || tags[0]>=0 || tags[1]>=0 ||")
    replace_cpp("                 <<\",\\\"pair_zero_prunes\\\":\"<<pair_zero_prunes<<\",\\\"pair_calls\\\":\"<<pair_calls","                 <<\",\\\"pair_zero_prunes\\\":\"<<pair_zero_prunes<<\",\\\"pair_calls\\\":\"<<pair_calls\n                 <<\",\\\"root_pair_checks\\\":\"<<root_pair_checks<<\",\\\"root_pair_domains\\\":\"<<root_pair_domains\n                 <<\",\\\"root_compatible_pairs\\\":\"<<root_compatible_pairs<<\",\\\"root_pair_empty_tags\\\":\"<<root_pair_empty_tags\n                 <<\",\\\"root_pair_unsupported_rows\\\":\"<<root_pair_unsupported_rows<<\",\\\"root_pair_applied\\\":\"<<root_pair_applied\n                 <<\",\\\"root_pair_restored\\\":\"<<root_pair_restored")
    assert sha(csrc.encode())==prev72["cpp_source_sha256"]
    prior_attempted=attempted_tags
    prior_exhausted=exhausted_tags
    attempted_tags=sorted(t[0] for t in combined72)
    exhausted_tags=sorted(t[0] for t in combined72 if t[2]=="EXHAUSTED")
    replace_cpp("const std::set<int> attempted={"+",".join(map(str,prior_attempted))+"};","const std::set<int> attempted={"+",".join(map(str,attempted_tags))+"};")
    replace_cpp("const std::set<int> exhausted={"+",".join(map(str,prior_exhausted))+"};","const std::set<int> exhausted={"+",".join(map(str,exhausted_tags))+"};")
    replace_cpp("    size_t max_depth=0;","    size_t max_depth=0;\n    bool prefer_long=false;\n    uint64_t chosen_edges=0,max_physical_edges=0,tag_best_edges=0,ordered_branch_nodes=0;")
    replace_cpp("struct TagTrial {int tag; uint64_t nodes; int outcome;};","struct TagTrial {int tag; uint64_t nodes; int outcome; uint64_t best_edges;};")
    replace_cpp("        ++nodes; max_depth=std::max(max_depth,chosen.size());","        ++nodes; max_depth=std::max(max_depth,chosen.size());\n        max_physical_edges=std::max(max_physical_edges,chosen_edges);\n        tag_best_edges=std::max(tag_best_edges,chosen_edges);")
    replace_cpp("        cover(c);\n        for(int i=a[c].d;i!=c;i=a[i].d) {","        // Value ordering only; all eligible live nodes remain admissible.\n        const bool ordered_mode=prefer_long && best<=256;\n        std::vector<int> ordered;\n        if(ordered_mode) {\n            for(int i=a[c].d;i!=c;i=a[i].d) {\n                int id=a[i].row;\n                if((eligible.empty() || std::binary_search(eligible.begin(),eligible.end(),id)) && tag_ok(id))\n                    ordered.push_back(i);\n            }\n            std::stable_sort(ordered.begin(),ordered.end(),[&](int x,int y) {\n                const Row &u=rows[a[x].row],&v=rows[a[y].row];\n                if(u.edges.size()!=v.edges.size()) return u.edges.size()>v.edges.size();\n                return u.columns.size()>v.columns.size();\n            });\n            ++ordered_branch_nodes;\n        }\n        cover(c);\n        size_t cursor=0;\n        for(int i=ordered_mode?(ordered.empty()?c:ordered[0]):a[c].d;i!=c;\n            i=ordered_mode?(++cursor<ordered.size()?ordered[cursor]:c):a[i].d) {")
    replace_cpp("                chosen.push_back(id);\n                for(int j=a[i].r;","                chosen.push_back(id);\n                chosen_edges+=row.edges.size();\n                for(int j=a[i].r;")
    replace_cpp("                chosen.pop_back();\n                if(h>=0)","                chosen.pop_back();\n                chosen_edges-=row.edges.size();\n                if(h>=0)")
    replace_cpp("uint64_t budget,double wall)\n      : a(ncols+1), count(ncols+1), rows(catalogue), forest(ncomp), limit(budget), seconds(wall) {","uint64_t budget,double wall,bool priority)\n      : a(ncols+1), count(ncols+1), rows(catalogue), forest(ncomp), limit(budget), seconds(wall), prefer_long(priority) {")
    replace_cpp("                forced_tag=t;\n                tag_slice_hit=false;","                forced_tag=t;\n                tag_best_edges=0;\n                tag_slice_hit=false;")
    replace_cpp("tag_trials.push_back({tag_values[t],nodes-before,found?1:(stopped?(tag_slice_hit?2:3):0)});","tag_trials.push_back({tag_values[t],nodes-before,found?1:(stopped?(tag_slice_hit?2:3):0),tag_best_edges});")
    replace_cpp("if(!chosen.empty() || forest.checkpoint()!=0 || tags[0]>=0 || tags[1]>=0 ||","if(!chosen.empty() || chosen_edges!=0 || forest.checkpoint()!=0 || tags[0]>=0 || tags[1]>=0 ||")
    replace_cpp("                 <<\",\\\"max_depth\\\":\"<<max_depth<<\",\\\"seconds\\\":\"<<elapsed()<<\",\\\"row_ids\\\":[\";","                 <<\",\\\"max_physical_edges\\\":\"<<max_physical_edges<<\",\\\"ordered_branch_nodes\\\":\"<<ordered_branch_nodes\n                 <<\",\\\"max_depth\\\":\"<<max_depth<<\",\\\"seconds\\\":\"<<elapsed()<<\",\\\"row_ids\\\":[\";")
    replace_cpp("        std::cout<<\"]}\\n\";","        std::cout<<\"],\\\"tag_edge_coverage\\\":[\";\n        for(size_t k=0;k<tag_trials.size();++k) {\n            if(k) std::cout<<',';\n            std::cout<<'['<<tag_trials[k].tag<<','<<tag_trials[k].best_edges<<']';\n        }\n        std::cout<<\"]}\\n\";")
    replace_cpp("if(argc!=5) throw std::runtime_error(\"usage: row_dlx problem seconds node_limit seed\");","if(argc!=5 && argc!=6) throw std::runtime_error(\"usage: row_dlx problem seconds node_limit seed [edge_priority]\");\n        if(argc==6 && std::string(argv[5])!=\"0\" && std::string(argv[5])!=\"1\") throw std::runtime_error(\"bad edge_priority\");")
    replace_cpp("Search(nprimary,ncols,ncomp,rows,std::stoull(argv[4]),std::stoull(argv[3]),seconds).run();","Search(nprimary,ncols,ncomp,rows,std::stoull(argv[4]),std::stoull(argv[3]),seconds,argc==6 && std::string(argv[5])==\"1\").run();")
    # Rebuild the exact predecessor before the independently scoped ordering changes.
    assert sha(csrc.encode())==prev73["cpp_source_sha256"]
    replace_cpp("#include <numeric>","#include <numeric>\n#include <map>")
    replace_cpp("    bool prefer_long=false;","    bool prefer_long=false, scarcity_priority=false;")
    replace_cpp("            auto rank=[&](int t) {int v=tag_values[t];return attempted.count(v)?(exhausted.count(v)?2:1):0;};","            // Mode 2 uses actual receipt coverage solely as a priority, never a cut.\n            const std::set<int> all_attempted={@ATT@};\n            const std::set<int> all_exhausted={@EXH@};\n            const std::map<int,int> deep_score={@DEEP@};\n            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(scarcity_priority) return deep_score.count(v)?0:(!all_attempted.count(v)?1:(all_exhausted.count(v)?3:2));\n                return attempted.count(v)?(exhausted.count(v)?2:1):0;\n            };".replace("@ATT@",",".join(map(str,sorted(t[0] for t in combined73)))).replace("@EXH@",",".join(map(str,sorted(t[0] for t in combined73 if t[2]=="EXHAUSTED")))).replace("@DEEP@",",".join("{%d,%d}"%(t,v) for t,v in sorted(deep_scores.items()))))
    replace_cpp("                if(rank(x)!=rank(y)) return rank(x)<rank(y);\n                // Preserve legacy fixture order.","                if(rank(x)!=rank(y)) return rank(x)<rank(y);\n                if(scarcity_priority && rank(x)==0) {\n                    int sx=deep_score.at(tag_values[x]), sy=deep_score.at(tag_values[y]);\n                    if(sx!=sy) return sx>sy;\n                }\n                // Preserve legacy fixture order.")
    replace_cpp("            for(int t:schedule) {attempt(t,slice);if(found || stopped) break;}","            for(int t:schedule) {\n                uint64_t quota=(scarcity_priority && rows.size()>=100 && deep_score.count(tag_values[t]))?16384:slice;\n                attempt(t,quota);if(found || stopped) break;\n            }")
    replace_cpp("            std::stable_sort(ordered.begin(),ordered.end(),[&](int x,int y) {\n                const Row &u=rows[a[x].row],&v=rows[a[y].row];","            // Integer scarcity score only changes the order of live candidates.\n            // Each active mandatory slot is weighted by its current raw domain size.\n            auto scarcity=[&](int i) {\n                uint64_t w=0;\n                for(int d:rows[a[i].row].columns) {\n                    int h=d+1;\n                    if(h!=c && !covered[h] && (a[h].l!=h || a[h].r!=h))\n                        w+=65536ULL/(1+static_cast<uint64_t>(count[h]));\n                }\n                return w;\n            };\n            std::stable_sort(ordered.begin(),ordered.end(),[&](int x,int y) {\n                if(scarcity_priority && best<=32) {\n                    auto sx=scarcity(x),sy=scarcity(y);\n                    if(sx!=sy) return sx>sy;\n                }\n                const Row &u=rows[a[x].row],&v=rows[a[y].row];")
    replace_cpp("uint64_t budget,double wall,bool priority)\n      : a(ncols+1), count(ncols+1), rows(catalogue), forest(ncomp), limit(budget), seconds(wall), prefer_long(priority) {","uint64_t budget,double wall,int priority)\n      : a(ncols+1), count(ncols+1), rows(catalogue), forest(ncomp), limit(budget), seconds(wall), prefer_long(priority!=0), scarcity_priority(priority==2) {")
    replace_cpp("if(argc==6 && std::string(argv[5])!=\"0\" && std::string(argv[5])!=\"1\")","if(argc==6 && std::string(argv[5])!=\"0\" && std::string(argv[5])!=\"1\" && std::string(argv[5])!=\"2\")")
    replace_cpp("seconds,argc==6 && std::string(argv[5])==\"1\").run();","seconds,argc==6?std::stoi(argv[5]):0).run();")
    # Generation 74 C++ must reconstruct byte-for-byte before the new mode.
    assert sha(csrc.encode())==prev74["cpp_source_sha256"]
    replace_cpp("    bool prefer_long=false, scarcity_priority=false;","    bool prefer_long=false, scarcity_priority=false, hall_priority=false;")
    replace_cpp("    void visit() {","    // For pairwise row-disjoint mandatory domains every completion needs\n    // distinct rows. Each chosen row owns its last column (a pole token\n    // in the physical catalogue), and no two selected rows may share it.\n    // Matching these tokens is a necessary relaxation, not a sufficiency test.\n    uint64_t pole_hall_calls=0,pole_hall_prunes=0,pole_hall_groups=0;\n    bool pole_hall() {\n        std::vector<int> cols,chosen_cols;\n        for(int c=a[0].r;c;c=a[c].r) if(count[c]<=16) cols.push_back(c);\n        if(cols.size()<3) return true;\n        std::stable_sort(cols.begin(),cols.end(),[&](int x,int y){return count[x]<count[y];});\n        std::vector<std::vector<int>> domains;\n        for(int c:cols) {\n            std::vector<int> tokens;\n            bool overlap=false;\n            for(int j=a[c].d;j!=c;j=a[j].d) {\n                int id=a[j].row;\n                if(!tag_ok(id)) continue;\n                const auto& rc=rows[id].columns;\n                for(int old:chosen_cols)\n                    if(std::find(rc.begin(),rc.end(),old-1)!=rc.end()) {overlap=true;break;}\n                if(overlap) break;\n                tokens.push_back(rc.back());\n            }\n            if(overlap) continue;\n            if(tokens.empty()) {++pole_hall_calls;++pole_hall_prunes;return false;}\n            std::sort(tokens.begin(),tokens.end());\n            tokens.erase(std::unique(tokens.begin(),tokens.end()),tokens.end());\n            chosen_cols.push_back(c);domains.push_back(std::move(tokens));\n            if(domains.size()==16) break;\n        }\n        if(domains.size()<3) return true;\n        ++pole_hall_calls;pole_hall_groups+=domains.size();\n        std::vector<int> match(count.size(),-1),seen(count.size(),0);\n        int stamp=0;\n        auto augment=[&](auto&& self,int i)->bool {\n            for(int t:domains[i]) {\n                if(seen[t]==stamp) continue;\n                seen[t]=stamp;\n                if(match[t]<0 || self(self,match[t])) {match[t]=i;return true;}\n            }\n            return false;\n        };\n        for(int i=0;i<static_cast<int>(domains.size());++i) {\n            ++stamp;\n            if(!augment(augment,i)) {++pole_hall_prunes;return false;}\n        }\n        return true;\n    }\n    void visit() {")
    replace_cpp("        int c=0;\n        std::vector<int> eligible,hidden,promoted;","        if(hall_priority && !pole_hall()) {remember(key);return;}\n        int c=0;\n        std::vector<int> eligible,hidden,promoted;")
    replace_cpp("scarcity_priority(priority==2) {","scarcity_priority(priority>=2), hall_priority(priority==3) {")
    replace_cpp("            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(scarcity_priority)","            const std::set<int> exhausted74={@EXH@};\n            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(hall_priority) return !all_attempted.count(v)?0:(exhausted74.count(v)?2:1);\n                if(scarcity_priority)".replace("@EXH@",",".join(map(str,sorted(t for t,o in latest_outcomes.items() if o=="EXHAUSTED")))))
    replace_cpp("if(scarcity_priority && rank(x)==0) {","if(scarcity_priority && !hall_priority && rank(x)==0) {")
    replace_cpp("uint64_t quota=(scarcity_priority && rows.size()>=100 && deep_score.count(tag_values[t]))?16384:slice;","uint64_t quota=(hall_priority && rows.size()>=100)?2048:((scarcity_priority && rows.size()>=100 && deep_score.count(tag_values[t]))?16384:slice);")
    replace_cpp("&& std::string(argv[5])!=\"2\") throw std::runtime_error(\"bad edge_priority\");","&& std::string(argv[5])!=\"2\" && std::string(argv[5])!=\"3\") throw std::runtime_error(\"bad edge_priority\");")
    replace_cpp("                 <<\",\\\"max_physical_edges\\\":\"<<max_physical_edges","                 <<\",\\\"pole_hall_calls\\\":\"<<pole_hall_calls<<\",\\\"pole_hall_prunes\\\":\"<<pole_hall_prunes<<\",\\\"pole_hall_groups\\\":\"<<pole_hall_groups\n                 <<\",\\\"max_physical_edges\\\":\"<<max_physical_edges")
    assert sha(csrc.encode())==prev75["cpp_source_sha256"]
    replace_cpp("bool prefer_long=false, scarcity_priority=false, hall_priority=false;","bool prefer_long=false, scarcity_priority=false, hall_priority=false, support_priority=false;")
    replace_cpp("uint64_t pole_hall_calls=0,pole_hall_prunes=0,pole_hall_groups=0;\n    bool pole_hall() {","uint64_t pole_hall_calls=0,pole_hall_prunes=0,pole_hall_groups=0;\n    uint64_t matching_forced=0,matching_removed=0,matching_replays=0;\n    bool pole_hall(std::vector<int>& required,std::vector<int>& removed) {")
    replace_cpp("        for(int i=0;i<static_cast<int>(domains.size());++i) {\n            ++stamp;\n            if(!augment(augment,i)) {++pole_hall_prunes;return false;}\n        }\n        return true;\n    }\n    void visit() {","        for(int i=0;i<static_cast<int>(domains.size());++i) {\n            ++stamp;\n            if(!augment(augment,i)) {++pole_hall_prunes;return false;}\n        }\n        if(!support_priority) return true;\n        // Domain i owns its matched token. An arc i -> j means i could\n        // instead take j's token; a free token terminates an alternating path.\n        // A matched token is compulsory iff its owner cannot reach a free token.\n        // An edge i -> j is supported iff it closes an alternating cycle or\n        // can reach a free token from j. This is the complete matching\n        // relaxation, not a sufficient physical-cover test.\n        int n=static_cast<int>(domains.size());\n        std::vector<uint32_t> reach(n,0);\n        std::vector<char> freepath(n,0);\n        std::vector<int> owner(n,-1);\n        for(int i=0;i<n;++i) for(int t:domains[i]) {\n            int j=match[t];\n            if(j<0) freepath[i]=1;\n            else {\n                reach[i]|=uint32_t(1)<<j;\n                if(j==i) owner[i]=t;\n            }\n        }\n        for(int j=0;j<n;++j) for(int i=0;i<n;++i)\n            if(reach[i]&(uint32_t(1)<<j)) {reach[i]|=reach[j];freepath[i]|=freepath[j];}\n        auto supported=[&](int i,int t) {\n            int j=match[t];\n            return j<0 || freepath[j] || (reach[j]&(uint32_t(1)<<i));\n        };\n        // For small controls independently enumerate all injective assignments\n        // and compare every edge and every compulsory token.\n        if(rows.size()<100 && n<=6) {\n            std::vector<int> choice(n,-1),used(count.size(),0),mandatory(count.size(),1);\n            std::vector<std::set<int>> allowed(n);\n            uint64_t solutions=0;\n            auto enumerate=[&](auto&& self,int i)->void {\n                if(i==n) {\n                    ++solutions;\n                    for(int k=0;k<n;++k) allowed[k].insert(choice[k]);\n                    for(size_t t=0;t<used.size();++t) if(!used[t]) mandatory[t]=0;\n                    return;\n                }\n                for(int t:domains[i]) if(!used[t]) {\n                    choice[i]=t;used[t]=1;self(self,i+1);used[t]=0;\n                }\n            };\n            enumerate(enumerate,0);\n            if(!solutions) throw std::runtime_error(\"matching support replay has no matching\");\n            for(int i=0;i<n;++i) {\n                if(owner[i]<0 || bool(mandatory[owner[i]])==bool(freepath[i]))\n                    throw std::runtime_error(\"mandatory matching token replay mismatch\");\n                for(int t:domains[i]) if(bool(allowed[i].count(t))!=supported(i,t))\n                    throw std::runtime_error(\"matching edge support replay mismatch\");\n            }\n            ++matching_replays;\n        }\n        for(int i=0;i<n;++i) {\n            if(owner[i]<0) throw std::runtime_error(\"unmatched Hall domain\");\n            if(!freepath[i]) {required.push_back(owner[i]+1);++matching_forced;}\n            int c=chosen_cols[i];\n            for(int j=a[c].d;j!=c;j=a[j].d) {\n                int id=a[j].row;\n                if(tag_ok(id) && !supported(i,rows[id].columns.back())) {\n                    removed.push_back(id);++matching_removed;\n                }\n            }\n        }\n        return true;\n    }\n    void visit() {")
    replace_cpp("        if(hall_priority && !pole_hall()) {remember(key);return;}\n        int c=0;\n        std::vector<int> eligible,hidden,promoted;","        int c=0;\n        std::vector<int> eligible,hidden,promoted,hall_required,hall_removed;\n        if(hall_priority && !pole_hall(hall_required,hall_removed)) {remember(key);return;}")
    replace_cpp("        // Each deletion/promotion follows from all completions of the current","        for(int id:hall_removed) {hide_row(id);hidden.push_back(id);}\n        for(int h:hall_required) if(promote(h)) promoted.push_back(h);\n        // Each deletion/promotion follows from all completions of the current")
    replace_cpp("scarcity_priority(priority>=2), hall_priority(priority==3) {","scarcity_priority(priority>=2), hall_priority(priority>=3), support_priority(priority==4) {")
    replace_cpp("&& std::string(argv[5])!=\"3\") throw std::runtime_error(\"bad edge_priority\");","&& std::string(argv[5])!=\"3\" && std::string(argv[5])!=\"4\") throw std::runtime_error(\"bad edge_priority\");")
    replace_cpp("                 <<\",\\\"max_physical_edges\\\":\"<<max_physical_edges","                 <<\",\\\"matching_forced\\\":\"<<matching_forced<<\",\\\"matching_removed\\\":\"<<matching_removed<<\",\\\"matching_replays\\\":\"<<matching_replays\n                 <<\",\\\"max_physical_edges\\\":\"<<max_physical_edges")
    replace_cpp("            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(hall_priority) return !all_attempted.count(v)?0:(exhausted74.count(v)?2:1);","            const std::set<int> attempted75={@ATT75@};\n            const std::set<int> exhausted75={@EXH75@};\n            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(support_priority) return !attempted75.count(v)?0:(exhausted75.count(v)?2:1);\n                if(hall_priority) return !all_attempted.count(v)?0:(exhausted74.count(v)?2:1);".replace("@ATT75@",",".join(map(str,sorted(latest_outcomes75)))).replace("@EXH75@",",".join(map(str,sorted(t for t,o in latest_outcomes75.items() if o=="EXHAUSTED")))))
    assert sha(csrc.encode())==prev76["cpp_source_sha256"]
    replace_cpp("hall_priority=false, support_priority=false;","hall_priority=false, support_priority=false, reserve_priority=false;")
    replace_cpp("support_priority(priority==4) {","support_priority(priority>=4), reserve_priority(priority==5) {")
    replace_cpp('&& std::string(argv[5])!="4") throw std::runtime_error("bad edge_priority");','&& std::string(argv[5])!="4" && std::string(argv[5])!="5") throw std::runtime_error("bad edge_priority");')
    replace_cpp("uint64_t matching_forced=0,matching_removed=0,matching_replays=0;","uint64_t matching_forced=0,matching_removed=0,matching_replays=0,reservation_scans=0,reservation_removed=0;")
    replace_cpp("        return true;\n    }\n    void visit() {","        // A compulsory token is occupied by a row selected from the\n        // disjoint domains. Every live row outside their union which uses\n        // that token conflicts with that mandatory selection. Reserve it\n        // to the union, even if its column was already primary. Restrict\n        // scanning for speed; omitting scans cannot remove a solution.\n        if(reserve_priority) {\n            int remaining=512;\n            for(int i=0;i<n;++i) if(!freepath[i]) {\n                int h=owner[i]+1;\n                if(count[h]>256 || count[h]>remaining) continue;\n                remaining-=count[h];\n                for(int j=a[h].d;j!=h;j=a[j].d) {\n                    int id=a[j].row;\n                    if(!tag_ok(id)) continue;\n                    ++reservation_scans;\n                    const auto& rc=rows[id].columns;\n                    bool inside=false;\n                    for(int c:chosen_cols) if(std::find(rc.begin(),rc.end(),c-1)!=rc.end()) {inside=true;break;}\n                    if(!inside) {removed.push_back(id);++reservation_removed;}\n                }\n            }\n            std::sort(removed.begin(),removed.end());\n            removed.erase(std::unique(removed.begin(),removed.end()),removed.end());\n        }\n        return true;\n    }\n    void visit() {")
    replace_cpp("                 <<\",\\\"matching_forced\\\":\"<<matching_forced","                 <<\",\\\"reservation_scans\\\":\"<<reservation_scans\n                 <<\",\\\"reservation_removed\\\":\"<<reservation_removed\n                 <<\",\\\"matching_forced\\\":\"<<matching_forced")
    replace_cpp("            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(support_priority)","            const std::set<int> attempted76={@ATT76@};\n            const std::set<int> exhausted76={@EXH76@};\n            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(reserve_priority) return !attempted76.count(v)?0:(exhausted76.count(v)?2:1);\n                if(support_priority)".replace("@ATT76@",",".join(map(str,sorted(latest_outcomes76)))).replace("@EXH76@",",".join(map(str,sorted(t for t,o in latest_outcomes76.items() if o=="EXHAUSTED")))))
    assert sha(csrc.encode())==prev77["cpp_source_sha256"]
    replace_cpp("bool prefer_long=false, scarcity_priority=false, hall_priority=false, support_priority=false, reserve_priority=false;","bool prefer_long=false, scarcity_priority=false, hall_priority=false, support_priority=false, reserve_priority=false, degree_hall_priority=false;")
    replace_cpp("reserve_priority(priority==5) {","reserve_priority(priority>=5), degree_hall_priority(priority==6) {")
    replace_cpp("&& std::string(argv[5])!=\"5\") throw std::runtime_error(\"bad edge_priority\");","&& std::string(argv[5])!=\"5\" && std::string(argv[5])!=\"6\") throw std::runtime_error(\"bad edge_priority\");")
    replace_cpp("    bool pole_hall(std::vector<int>& required,std::vector<int>& removed) {","    uint64_t degree_hall_calls=0,degree_hall_prunes=0,degree_hall_removed=0,degree_hall_forced=0,degree_hall_reserved=0,degree_hall_replays=0;\n    // Select a second exclusive token from each row, excluding its mandatory\n    // anchor and its existing last-column pole token. Skip domains with any\n    // row lacking such a token. A completion selects distinct rows, and all\n    // columns are exclusive: the representatives therefore form an injection.\n    // Choosing the least populated column is a deterministic heuristic only.\n    bool degree_hall(const std::vector<int>& anchors,std::vector<int>& required,std::vector<int>& removed) {\n        std::vector<int> cs;\n        std::vector<std::vector<int>> ds;\n        auto project=[&](int id,int c) {\n            const auto& rc=rows[id].columns;\n            int best=-1;\n            for(int t:rc) if(t!=c-1 && t!=rc.back()) {\n                if(best<0 || count[t+1]<count[best+1] || (count[t+1]==count[best+1] && t<best)) best=t;\n            }\n            return best;\n        };\n        for(int c:anchors) {\n            std::vector<int> ts;\n            bool missing=false;\n            for(int j=a[c].d;j!=c;j=a[j].d) {\n                int id=a[j].row;\n                if(!tag_ok(id)) continue;\n                int t=project(id,c);\n                if(t<0) {missing=true;break;}\n                ts.push_back(t);\n            }\n            if(missing || ts.empty()) continue;\n            std::sort(ts.begin(),ts.end());\n            ts.erase(std::unique(ts.begin(),ts.end()),ts.end());\n            cs.push_back(c);ds.push_back(std::move(ts));\n        }\n        int n=static_cast<int>(ds.size());\n        if(n<3) return true;\n        ++degree_hall_calls;\n        std::vector<int> match(count.size(),-1),seen(count.size(),0);\n        int stamp=0;\n        auto augment=[&](auto&& self,int i)->bool {\n            for(int t:ds[i]) {\n                if(seen[t]==stamp) continue;\n                seen[t]=stamp;\n                if(match[t]<0 || self(self,match[t])) {match[t]=i;return true;}\n            }\n            return false;\n        };\n        for(int i=0;i<n;++i) {\n            ++stamp;\n            if(!augment(augment,i)) {++degree_hall_prunes;return false;}\n        }\n        std::vector<uint32_t> reach(n,0);\n        std::vector<char> freepath(n,0);\n        std::vector<int> owner(n,-1);\n        for(int i=0;i<n;++i) for(int t:ds[i]) {\n            int j=match[t];\n            if(j<0) freepath[i]=1;\n            else {\n                reach[i]|=uint32_t(1)<<j;\n                if(j==i) owner[i]=t;\n            }\n        }\n        for(int j=0;j<n;++j) for(int i=0;i<n;++i)\n            if(reach[i]&(uint32_t(1)<<j)) {reach[i]|=reach[j];freepath[i]|=freepath[j];}\n        auto supported=[&](int i,int t) {\n            int j=match[t];\n            return j<0 || freepath[j] || (reach[j]&(uint32_t(1)<<i));\n        };\n        // Independent tiny matching oracle, not a physical-cover assumption.\n        if(rows.size()<100 && n<=6) {\n            std::vector<int> choice(n,-1),used(count.size(),0),mandatory(count.size(),1);\n            std::vector<std::set<int>> allowed(n);\n            uint64_t solutions=0;\n            auto enumerate=[&](auto&& self,int i)->void {\n                if(i==n) {\n                    ++solutions;\n                    for(int k=0;k<n;++k) allowed[k].insert(choice[k]);\n                    for(size_t t=0;t<used.size();++t) if(!used[t]) mandatory[t]=0;\n                    return;\n                }\n                for(int t:ds[i]) if(!used[t]) {\n                    choice[i]=t;used[t]=1;self(self,i+1);used[t]=0;\n                }\n            };\n            enumerate(enumerate,0);\n            if(!solutions) throw std::runtime_error(\"degree matching replay missing\");\n            for(int i=0;i<n;++i) {\n                if(owner[i]<0 || bool(mandatory[owner[i]])==bool(freepath[i]))\n                    throw std::runtime_error(\"degree mandatory token mismatch\");\n                for(int t:ds[i]) if(bool(allowed[i].count(t))!=supported(i,t))\n                    throw std::runtime_error(\"degree matching edge mismatch\");\n            }\n            ++degree_hall_replays;\n        }\n        for(int i=0;i<n;++i) {\n            if(owner[i]<0) throw std::runtime_error(\"unmatched degree projection\");\n            int c=cs[i];\n            for(int j=a[c].d;j!=c;j=a[j].d) {\n                int id=a[j].row;\n                if(tag_ok(id) && !supported(i,project(id,c))) {\n                    removed.push_back(id);++degree_hall_removed;\n                }\n            }\n        }\n        int remaining=256;\n        for(int i=0;i<n;++i) if(!freepath[i]) {\n            int t=owner[i],h=t+1;\n            required.push_back(h);++degree_hall_forced;\n            if(count[h]>128 || count[h]>remaining) continue;\n            remaining-=count[h];\n            for(int j=a[h].d;j!=h;j=a[j].d) {\n                int id=a[j].row;\n                if(!tag_ok(id)) continue;\n                // A compulsory representative must be occupied by the\n                // selected row projecting to it, not merely by a row\n                // which contains it as an unprojected extra column.\n                bool valid=false;\n                const auto& rc=rows[id].columns;\n                for(int k=0;k<n;++k) if(std::find(rc.begin(),rc.end(),cs[k]-1)!=rc.end()) {\n                    if(project(id,cs[k])==t && supported(k,t)) valid=true;\n                    break;\n                }\n                if(!valid) {removed.push_back(id);++degree_hall_reserved;}\n            }\n        }\n        return true;\n    }\n    bool pole_hall(std::vector<int>& required,std::vector<int>& removed) {")
    replace_cpp("        return true;\n    }\n    void visit() {","        if(degree_hall_priority) {\n            if(!degree_hall(chosen_cols,required,removed)) return false;\n            std::sort(removed.begin(),removed.end());\n            removed.erase(std::unique(removed.begin(),removed.end()),removed.end());\n        }\n        return true;\n    }\n    void visit() {")
    replace_cpp("                 <<\",\\\"reservation_scans\\\":\"<<reservation_scans","                 <<\",\\\"degree_hall_calls\\\":\"<<degree_hall_calls\n                 <<\",\\\"degree_hall_prunes\\\":\"<<degree_hall_prunes\n                 <<\",\\\"degree_hall_removed\\\":\"<<degree_hall_removed\n                 <<\",\\\"degree_hall_forced\\\":\"<<degree_hall_forced\n                 <<\",\\\"degree_hall_reserved\\\":\"<<degree_hall_reserved\n                 <<\",\\\"degree_hall_replays\\\":\"<<degree_hall_replays\n                 <<\",\\\"reservation_scans\\\":\"<<reservation_scans")
    replace_cpp("            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(reserve_priority)","            const std::set<int> attempted77={@ATT77@};\n            const std::set<int> exhausted77={@EXH77@};\n            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(degree_hall_priority) return !attempted77.count(v)?0:(exhausted77.count(v)?2:1);\n                if(reserve_priority)".replace("@ATT77@",",".join(map(str,sorted(latest_outcomes77)))).replace("@EXH77@",",".join(map(str,sorted(t for t,o in latest_outcomes77.items() if o=="EXHAUSTED")))))
    assert sha(csrc.encode())==prev78["cpp_source_sha256"]
    replace_cpp("        if(degree_hall_priority) {\n            if(!degree_hall(chosen_cols,required,removed)) return false;","        // Optional exact pruning only: the full-size search postpones costly\n        // secondary projections until at least 24 physical edges are chosen.\n        if(degree_hall_priority && (rows.size()<100 || chosen_edges>=24)) {\n            if(!degree_hall(chosen_cols,required,removed)) return false;")
    replace_cpp("            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(degree_hall_priority) return !attempted77.count(v)?0:(exhausted77.count(v)?2:1);","            const std::set<int> attempted78={@ATT@};\n            const std::set<int> exhausted78={@EXH@};\n            const std::map<int,int> deep78={@DEEP@};\n            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(degree_hall_priority && rows.size()>=100) return deep78.count(v)?0:(!attempted78.count(v)?1:(exhausted78.count(v)?3:2));\n                if(degree_hall_priority) return !attempted77.count(v)?0:(exhausted77.count(v)?2:1);".replace("@ATT@",",".join(map(str,sorted(latest_outcomes78)))).replace("@EXH@",",".join(map(str,sorted(t for t,o in latest_outcomes78.items() if o=="EXHAUSTED")))).replace("@DEEP@",",".join("{%d,%d}"%(t,v) for t,v in sorted(deep78.items()))))
    replace_cpp("                if(rank(x)!=rank(y)) return rank(x)<rank(y);\n                if(scarcity_priority && !hall_priority && rank(x)==0) {","                if(rank(x)!=rank(y)) return rank(x)<rank(y);\n                if(degree_hall_priority && rows.size()>=100 && rank(x)==0) {\n                    int sx=deep78.at(tag_values[x]), sy=deep78.at(tag_values[y]);\n                    if(sx!=sy) return sx>sy;\n                }\n                if(scarcity_priority && !hall_priority && rank(x)==0) {")
    replace_cpp("                uint64_t quota=(hall_priority && rows.size()>=100)?2048:((scarcity_priority && rows.size()>=100 && deep_score.count(tag_values[t]))?16384:slice);","                uint64_t quota=(degree_hall_priority && rows.size()>=100 && deep78.count(tag_values[t]))?16384:((hall_priority && rows.size()>=100)?2048:((scarcity_priority && rows.size()>=100 && deep_score.count(tag_values[t]))?16384:slice));")
    assert sha(csrc.encode())==prev79["cpp_source_sha256"]
    replace_cpp("    uint64_t chosen_edges=0,max_physical_edges=0,tag_best_edges=0,ordered_branch_nodes=0;", "    bool rank_priority=false,rank_enabled=false;\n    int degree_primary=0;\n    uint64_t rank_calls=0,rank_prunes=0,rank_aborts=0,rank_scans=0;\n    uint64_t chosen_edges=0,max_physical_edges=0,tag_best_edges=0,ordered_branch_nodes=0;")
    replace_cpp("    void visit() {", "    // Every remaining row contributes two distinct degree slots per physical\n    // edge (checked for the entire catalogue in the constructor). Any\n    // completion therefore needs exactly uncovered_degree_slots/2 edges.\n    // Their union with the current forest must be acyclic. The graphic\n    // rank of the union of all live tag-compatible candidate edges after\n    // contracting the current forest is an upper bound on that number.\n    // Duplicate candidate edges are harmless; individually cyclic rows may\n    // be retained in this relaxation. Only a complete insufficient-rank\n    // scan prunes. Early saturation or scan-budget abort retains the node.\n    bool residual_rank_ok() {\n        ++rank_calls;\n        std::vector<int> cols;\n        for(int h=1;h<=degree_primary;++h) if(!covered[h]) cols.push_back(h);\n        if(cols.size()%2) {++rank_prunes;return false;}\n        size_t need=cols.size()/2,added=0;\n        if(!need) return true;\n        std::sort(cols.begin(),cols.end(),[&](int x,int y){return count[x]<count[y];});\n        auto mark=forest.checkpoint();\n        unsigned scans=0;\n        for(int h:cols) for(int j=a[h].d;j!=h;j=a[j].d) {\n            if(++scans>4096) {forest.rollback(mark);++rank_aborts;return true;}\n            ++rank_scans;\n            int id=a[j].row;\n            if(!tag_ok(id)) continue;\n            for(auto [u,v]:rows[id].edges) if(forest.join(u,v)) {\n                if(++added>=need) {forest.rollback(mark);return true;}\n            }\n        }\n        forest.rollback(mark);\n        ++rank_prunes;return false;\n    }\n    void visit() {")
    replace_cpp("        std::string key;\n        if(rows.size()<100) {", "        if(rank_enabled && rows.size()<100 && !residual_rank_ok()) return;\n        std::string key;\n        if(rows.size()<100) {")
    replace_cpp("        if(c>original_primary) ++promoted_branch_nodes;", "        if(rank_enabled && rows.size()>=100 && chosen_edges>=28 && !residual_rank_ok()) {rollback_local();remember(key);return;}\n        if(c>original_primary) ++promoted_branch_nodes;")
    replace_cpp("degree_hall_priority(priority==6) {", "degree_hall_priority(priority>=6), rank_priority(priority==7) {")
    replace_cpp("        initial_common_tags=common_tags;\n    }", "        initial_common_tags=common_tags;\n        // The only excluded original primary columns are the two exclusive\n        // midpoint anchors when they occupy the final two slots. Verify the\n        // exact cardinality invariant on every catalogue row before enabling.\n        degree_primary=nprimary;\n        if(half_anchor[0]==nprimary-1 && half_anchor[1]==nprimary) degree_primary-=2;\n        rank_enabled=rank_priority;\n        for(const auto& row:rows) {\n            size_t d=0;for(int c:row.columns) if(c<degree_primary) ++d;\n            if(d!=2*row.edges.size()) {rank_enabled=false;break;}\n        }\n    }")
    replace_cpp("            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(degree_hall_priority && rows.size()>=100) return deep78.count(v)?0:(!attempted78.count(v)?1:(exhausted78.count(v)?3:2));", "            const std::set<int> attempted79={@ATT79@};\n            const std::set<int> exhausted79={@EXH79@};\n            auto rank=[&](int t) {\n                int v=tag_values[t];\n                if(rank_priority && rows.size()>=100) return !attempted79.count(v)?0:(exhausted79.count(v)?2:1);\n                if(degree_hall_priority && rows.size()>=100) return deep78.count(v)?0:(!attempted78.count(v)?1:(exhausted78.count(v)?3:2));" .replace("@ATT79@",",".join(map(str,sorted(latest_outcomes79)))).replace("@EXH79@",",".join(map(str,sorted(t for t,o in latest_outcomes79.items() if o=="EXHAUSTED")))))
    replace_cpp("if(degree_hall_priority && rows.size()>=100 && rank(x)==0) {", "if(!rank_priority && degree_hall_priority && rows.size()>=100 && rank(x)==0) {")
    replace_cpp("uint64_t quota=(degree_hall_priority && rows.size()>=100 && deep78.count(tag_values[t]))?16384:", "uint64_t quota=(rank_priority && rows.size()>=100)?2048:(degree_hall_priority && rows.size()>=100 && deep78.count(tag_values[t]))?16384:")
    replace_cpp("                 <<\",\\\"max_physical_edges\\\":\"<<max_physical_edges", "                 <<\",\\\"rank_enabled\\\":\"<<(rank_enabled?1:0)\n                 <<\",\\\"rank_calls\\\":\"<<rank_calls\n                 <<\",\\\"rank_prunes\\\":\"<<rank_prunes\n                 <<\",\\\"rank_aborts\\\":\"<<rank_aborts\n                 <<\",\\\"rank_scans\\\":\"<<rank_scans\n                 <<\",\\\"max_physical_edges\\\":\"<<max_physical_edges")
    replace_cpp("std::string(argv[5])!=\"6\") throw std::runtime_error(\"bad edge_priority\");", "std::string(argv[5])!=\"6\" && std::string(argv[5])!=\"7\") throw std::runtime_error(\"bad edge_priority\");")
    assert sha(csrc.encode())==prev80["cpp_source_sha256"]
    replace_cpp("bool rank_priority=false,rank_enabled=false;", "bool rank_priority=false,rank_enabled=false,local_rank_priority=false;\n    uint64_t local_rank_calls=0,local_rank_prunes=0,local_rank_scans=0;")
    replace_cpp("rank_priority(priority==7) {", "rank_priority(priority>=7), local_rank_priority(priority==8) {")
    replace_cpp("rank_enabled=rank_priority;", "rank_enabled=rank_priority && !local_rank_priority;")
    replace_cpp("        if(domains.size()<3) return true;\n        ++pole_hall_calls;", "        // The selected mandatory domains have pairwise disjoint live row sets.\n        // Every completion must choose a distinct row from each domain. For\n        // each prefix of these domains, the sum of their minimum edge counts\n        // lower-bounds the number of selected forest edges in that prefix.\n        // The contracted union graphic rank is an upper bound. A deficient\n        // prefix is impossible even if the global remaining graph has rank.\n        if(local_rank_priority && (rows.size()<100 || chosen_edges>=16)) {\n            ++local_rank_calls;\n            auto mark=forest.checkpoint();\n            size_t needed=0,rank=0;\n            for(int c:chosen_cols) {\n                size_t minimum=static_cast<size_t>(-1);\n                for(int j=a[c].d;j!=c;j=a[j].d) {\n                    int id=a[j].row;\n                    if(!tag_ok(id)) continue;\n                    ++local_rank_scans;\n                    minimum=std::min(minimum,rows[id].edges.size());\n                    for(auto [u,v]:rows[id].edges) if(forest.join(u,v)) ++rank;\n                }\n                if(minimum==static_cast<size_t>(-1)) {\n                    forest.rollback(mark); ++local_rank_prunes; return false;\n                }\n                needed+=minimum;\n                if(rank<needed) {\n                    forest.rollback(mark); ++local_rank_prunes; return false;\n                }\n            }\n            forest.rollback(mark);\n        }\n        if(domains.size()<3) return true;\n        ++pole_hall_calls;")
    replace_cpp("                if(rank_priority && rows.size()>=100) return !attempted79.count(v)?0:(exhausted79.count(v)?2:1);", "                if(local_rank_priority && rows.size()>=100) return !attempted80.count(v)?0:(exhausted80.count(v)?2:1);\n                if(rank_priority && rows.size()>=100) return !attempted79.count(v)?0:(exhausted79.count(v)?2:1);")
    replace_cpp("            auto rank=[&](int t) {", "            const std::set<int> attempted80={@ATT80@};\n            const std::set<int> exhausted80={@EXH80@};\n            auto rank=[&](int t) {".replace("@ATT80@",",".join(map(str,sorted(latest_outcomes80)))).replace("@EXH80@",",".join(map(str,sorted(t for t,o in latest_outcomes80.items() if o=="EXHAUSTED")))))
    replace_cpp("                 <<\",\\\"rank_enabled\\\":\"<<(rank_enabled?1:0)", "                 <<\",\\\"local_rank_enabled\\\":\"<<(local_rank_priority?1:0)\n                 <<\",\\\"local_rank_calls\\\":\"<<local_rank_calls\n                 <<\",\\\"local_rank_prunes\\\":\"<<local_rank_prunes\n                 <<\",\\\"local_rank_scans\\\":\"<<local_rank_scans\n                 <<\",\\\"rank_enabled\\\":\"<<(rank_enabled?1:0)")
    replace_cpp("std::string(argv[5])!=\"7\") throw std::runtime_error(\"bad edge_priority\");", "std::string(argv[5])!=\"7\" && std::string(argv[5])!=\"8\") throw std::runtime_error(\"bad edge_priority\");")
    assert sha(csrc.encode())==prev81["cpp_source_sha256"]
    replace_cpp("local_rank_priority=false;", "local_rank_priority=false,tight_rank_priority=false;\n    uint64_t tight_rank_checks=0,tight_rank_removed=0,tight_rank_prunes=0;")
    replace_cpp("local_rank_priority(priority==8) {", "local_rank_priority(priority>=8), tight_rank_priority(priority==9) {")
    replace_cpp("            for(int c:chosen_cols) {\n                size_t minimum=static_cast<size_t>(-1);", "            for(int c:chosen_cols) {\n                // If previous disjoint domains require as many edges as their\n                // union rank, every completion spans exactly the same partition.\n                // Test each row of the next disjoint domain after contraction.\n                // Rejected rows cannot occur in any forest completion. Preserve\n                // the original relaxed union and defer deletions to the caller.\n                if(tight_rank_priority && needed>0 && rank==needed) {\n                    ++tight_rank_checks;\n                    bool supported=false;\n                    auto tight_mark=forest.checkpoint();\n                    for(int j=a[c].d;j!=c;j=a[j].d) {\n                        int id=a[j].row;\n                        if(!tag_ok(id)) continue;\n                        bool ok=true;\n                        for(auto [u,v]:rows[id].edges) if(!forest.join(u,v)) {ok=false;break;}\n                        forest.rollback(tight_mark);\n                        if(ok) supported=true;\n                        else {removed.push_back(id);++tight_rank_removed;}\n                    }\n                    if(!supported) {forest.rollback(mark);++tight_rank_prunes;return false;}\n                }\n                size_t minimum=static_cast<size_t>(-1);")
    replace_cpp("                if(local_rank_priority && rows.size()>=100) return !attempted80.count(v)?0:(exhausted80.count(v)?2:1);", "                if(tight_rank_priority && rows.size()>=100) return !attempted81.count(v)?0:(exhausted81.count(v)?2:1);\n                if(local_rank_priority && rows.size()>=100) return !attempted80.count(v)?0:(exhausted80.count(v)?2:1);")
    replace_cpp("            auto rank=[&](int t) {", "            const std::set<int> attempted81={@ATT81@};\n            const std::set<int> exhausted81={@EXH81@};\n            auto rank=[&](int t) {".replace("@ATT81@",",".join(map(str,sorted(latest_outcomes81)))).replace("@EXH81@",",".join(map(str,sorted(t for t,o in latest_outcomes81.items() if o=="EXHAUSTED")))))
    replace_cpp("                 <<\",\\\"local_rank_enabled\\\":\"<<(local_rank_priority?1:0)", "                 <<\",\\\"tight_rank_enabled\\\":\"<<(tight_rank_priority?1:0)\n                 <<\",\\\"tight_rank_checks\\\":\"<<tight_rank_checks\n                 <<\",\\\"tight_rank_removed\\\":\"<<tight_rank_removed\n                 <<\",\\\"tight_rank_prunes\\\":\"<<tight_rank_prunes\n                 <<\",\\\"local_rank_enabled\\\":\"<<(local_rank_priority?1:0)")
    replace_cpp("std::string(argv[5])!=\"8\") throw std::runtime_error(\"bad edge_priority\");", "std::string(argv[5])!=\"8\" && std::string(argv[5])!=\"9\") throw std::runtime_error(\"bad edge_priority\");")
    assert sha(csrc.encode())==prev82["cpp_source_sha256"]
    replace_cpp("local_rank_priority=false,tight_rank_priority=false;", "local_rank_priority=false,tight_rank_priority=false,slack_rank_priority=false;\n    uint64_t slack_rank_checks=0,slack_rank_removed=0,slack_rank_positive_removed=0,slack_rank_prunes=0,slack_rank_min_lifts=0;")
    replace_cpp("tight_rank_priority(priority==9) {", "tight_rank_priority(priority>=9), slack_rank_priority(priority==10) {")
    replace_cpp("                if(tight_rank_priority && needed>0 && rank==needed) {", "                // A prefix needs at least \"needed\" edges, but its relaxed\n                // union has rank \"rank\". With a proposed row R, a forest\n                // can use at most rank + gain(R) edges in that union.\n                // Thus loss(R) = |R|-gain(R) cannot exceed rank-needed.\n                // This extends tight-prefix support to positive rank slack.\n                // Keep the relaxed union and lift minima only on supported\n                // rows; deferred deletions retain reversible search state.\n                size_t support_minimum=static_cast<size_t>(-1);\n                if(slack_rank_priority && needed>0 && rank>=needed && rank-needed<=2) {\n                    ++slack_rank_checks;\n                    auto slack_mark=forest.checkpoint();\n                    size_t slack=rank-needed;\n                    for(int j=a[c].d;j!=c;j=a[j].d) {\n                        int id=a[j].row;\n                        if(!tag_ok(id)) continue;\n                        size_t loss=0;\n                        for(auto [u,v]:rows[id].edges) if(!forest.join(u,v)) ++loss;\n                        forest.rollback(slack_mark);\n                        if(loss>slack) {\n                            removed.push_back(id);++slack_rank_removed;\n                            if(slack) ++slack_rank_positive_removed;\n                        } else support_minimum=std::min(support_minimum,rows[id].edges.size());\n                    }\n                    if(support_minimum==static_cast<size_t>(-1)) {forest.rollback(mark);++slack_rank_prunes;return false;}\n                } else if(tight_rank_priority && needed>0 && rank==needed) {")
    replace_cpp("                needed+=minimum;\n                if(rank<needed) {", "                if(support_minimum!=static_cast<size_t>(-1) && support_minimum>minimum) {minimum=support_minimum;++slack_rank_min_lifts;}\n                needed+=minimum;\n                if(rank<needed) {")
    replace_cpp("                if(tight_rank_priority && rows.size()>=100) return !attempted81.count(v)?0:(exhausted81.count(v)?2:1);", "                if(slack_rank_priority && rows.size()>=100) return !attempted82.count(v)?0:(exhausted82.count(v)?2:1);\n                if(tight_rank_priority && rows.size()>=100) return !attempted81.count(v)?0:(exhausted81.count(v)?2:1);")
    replace_cpp("            auto rank=[&](int t) {", "            const std::set<int> attempted82={@ATT82@};\n            const std::set<int> exhausted82={@EXH82@};\n            auto rank=[&](int t) {".replace("@ATT82@",",".join(map(str,sorted(latest_outcomes82)))).replace("@EXH82@",",".join(map(str,sorted(t for t,o in latest_outcomes82.items() if o=="EXHAUSTED")))))
    replace_cpp("                 <<\",\\\"tight_rank_enabled\\\":\"<<(tight_rank_priority?1:0)", "                 <<\",\\\"slack_rank_enabled\\\":\"<<(slack_rank_priority?1:0)\n                 <<\",\\\"slack_rank_checks\\\":\"<<slack_rank_checks\n                 <<\",\\\"slack_rank_removed\\\":\"<<slack_rank_removed\n                 <<\",\\\"slack_rank_positive_removed\\\":\"<<slack_rank_positive_removed\n                 <<\",\\\"slack_rank_prunes\\\":\"<<slack_rank_prunes\n                 <<\",\\\"slack_rank_min_lifts\\\":\"<<slack_rank_min_lifts\n                 <<\",\\\"tight_rank_enabled\\\":\"<<(tight_rank_priority?1:0)")
    replace_cpp("std::string(argv[5])!=\"9\") throw std::runtime_error(\"bad edge_priority\");", "std::string(argv[5])!=\"9\" && std::string(argv[5])!=\"10\") throw std::runtime_error(\"bad edge_priority\");")
    assert sha(csrc.encode())==prev83["cpp_source_sha256"]
    replace_cpp("tight_rank_priority=false,slack_rank_priority=false;", "tight_rank_priority=false,slack_rank_priority=false,filtered_rank_priority=false;\n    uint64_t filtered_union_rows_skipped=0;")
    replace_cpp("slack_rank_priority(priority==10) {", "slack_rank_priority(priority>=10), filtered_rank_priority(priority==11) {")
    replace_cpp("                size_t support_minimum=static_cast<size_t>(-1);", "                // A rejected row has no forest completion, so its edges need not enter\n                // the relaxed union for any subsequent prefix. Record the domain-local\n                // removal interval; do not change the DLX structure during this scan.\n                size_t domain_removed_start=removed.size();\n                size_t support_minimum=static_cast<size_t>(-1);")
    replace_cpp("                    ++local_rank_scans;\n                    minimum=std::min(minimum,rows[id].edges.size());\n                    for(auto [u,v]:rows[id].edges) if(forest.join(u,v)) ++rank;", "                    ++local_rank_scans;\n                    minimum=std::min(minimum,rows[id].edges.size());\n                    if(filtered_rank_priority && std::find(removed.begin()+domain_removed_start,removed.end(),id)!=removed.end()) {++filtered_union_rows_skipped;continue;}\n                    for(auto [u,v]:rows[id].edges) if(forest.join(u,v)) ++rank;")
    replace_cpp("                if(slack_rank_priority && rows.size()>=100) return !attempted82.count(v)?0:(exhausted82.count(v)?2:1);", "                if(filtered_rank_priority && rows.size()>=100) return !attempted83.count(v)?0:(exhausted83.count(v)?2:1);\n                if(slack_rank_priority && rows.size()>=100) return !attempted82.count(v)?0:(exhausted82.count(v)?2:1);")
    replace_cpp("            auto rank=[&](int t) {", "            const std::set<int> attempted83={@ATT83@};\n            const std::set<int> exhausted83={@EXH83@};\n            auto rank=[&](int t) {".replace("@ATT83@",",".join(map(str,sorted(latest_outcomes83)))).replace("@EXH83@",",".join(map(str,sorted(t for t,o in latest_outcomes83.items() if o=="EXHAUSTED")))))
    replace_cpp("                 <<\",\\\"slack_rank_enabled\\\":\"<<(slack_rank_priority?1:0)", "                 <<\",\\\"filtered_rank_enabled\\\":\"<<(filtered_rank_priority?1:0)\n                 <<\",\\\"filtered_union_rows_skipped\\\":\"<<filtered_union_rows_skipped\n                 <<\",\\\"slack_rank_enabled\\\":\"<<(slack_rank_priority?1:0)")
    replace_cpp("std::string(argv[5])!=\"10\") throw std::runtime_error(\"bad edge_priority\");", "std::string(argv[5])!=\"10\" && std::string(argv[5])!=\"11\") throw std::runtime_error(\"bad edge_priority\");")
    cppsrc=tmp/"secondary-row-dlx.cpp";cppsrc.write_text(csrc)
    exe=tmp/"secondary-row-dlx"
    compiler=shutil.which("g++")
    assert compiler is not None
    version=subprocess.check_output([compiler,"--version"],env=env,text=True,timeout=10)
    subprocess.run([compiler,"-std=c++17","-O3","-DNDEBUG",str(cppsrc),"-o",str(exe)],env=env,check=True,timeout=90)
    binary_sha=sha(exe.read_bytes())
    def forest_ok(edges):
        parent={}
        def find(x):
            while x in parent:x=parent[x]
            return x
        for a,b in edges:
            u,v=find(a),find(b)
            if u==v:return False
            parent[u]=v
        return True
    def valid_cover(rows,ids,nprimary):
        columns=[c for i in ids for c in rows[i][0]]
        tags=[tuple(rows[i][2:]) for i in ids if len(rows[i])==4 and rows[i][2]>=0]
        paired=not tags or (len(tags)==2 and {t[0] for t in tags}=={0,1} and tags[0][1]==tags[1][1])
        return paired and len(set(columns))==len(columns) and set(range(nprimary))<=set(columns) and forest_ok([e for i in ids for e in rows[i][1]])
    def small_test(rows,nprimary,ncols,ncomp,name,priority=False):
        fn=tmp/"small-cover.txt"
        with fn.open("w") as f:
            f.write(f"{nprimary} {ncols} {ncomp} {len(rows)}\n")
            for row in rows:
                cols,edges=row[:2]
                half,tag=row[2:] if len(row)==4 else (-1,-1)
                f.write(" ".join(map(str,[len(cols),len(edges),half,tag,*cols,*(a for e in edges for a in e)]))+"\n")
        want=any(valid_cover(rows,[i for i in range(len(rows)) if m>>i&1],nprimary) for m in range(1<<len(rows)))
        run=subprocess.run([str(exe),str(fn),"3","0","0",str(int(priority))],env=env,check=False,capture_output=True,text=True,timeout=10)
        assert run.returncode==0,(name,run.returncode,run.stdout,run.stderr)
        got=json.loads(run.stdout)
        assert got["status"]==("FOUND" if want else "EXHAUSTED"),(name,want,got)
        if want:assert valid_cover(rows,got["row_ids"],nprimary)
        return dict(name=name,expected=want,status=got["status"],filtered_rank_enabled=got["filtered_rank_enabled"],filtered_union_rows_skipped=got["filtered_union_rows_skipped"],slack_rank_enabled=got["slack_rank_enabled"],slack_rank_checks=got["slack_rank_checks"],slack_rank_removed=got["slack_rank_removed"],slack_rank_positive_removed=got["slack_rank_positive_removed"],slack_rank_prunes=got["slack_rank_prunes"],slack_rank_min_lifts=got["slack_rank_min_lifts"],tight_rank_enabled=got["tight_rank_enabled"],tight_rank_checks=got["tight_rank_checks"],tight_rank_removed=got["tight_rank_removed"],tight_rank_prunes=got["tight_rank_prunes"],local_rank_enabled=got["local_rank_enabled"],local_rank_calls=got["local_rank_calls"],local_rank_prunes=got["local_rank_prunes"],local_rank_scans=got["local_rank_scans"],rank_enabled=got["rank_enabled"],rank_calls=got["rank_calls"],rank_prunes=got["rank_prunes"],rank_aborts=got["rank_aborts"],rank_scans=got["rank_scans"],pole_hall_calls=got["pole_hall_calls"],pole_hall_prunes=got["pole_hall_prunes"],pole_hall_groups=got["pole_hall_groups"],matching_forced=got["matching_forced"],matching_removed=got["matching_removed"],matching_replays=got["matching_replays"],reservation_scans=got["reservation_scans"],reservation_removed=got["reservation_removed"],degree_hall_calls=got["degree_hall_calls"],degree_hall_prunes=got["degree_hall_prunes"],degree_hall_removed=got["degree_hall_removed"],degree_hall_forced=got["degree_hall_forced"],degree_hall_reserved=got["degree_hall_reserved"],degree_hall_replays=got["degree_hall_replays"],row_ids=got["row_ids"],max_physical_edges=got["max_physical_edges"],ordered_branch_nodes=got["ordered_branch_nodes"],pair_checks=got["pair_checks"],pair_removed=got["pair_removed"],pair_zero_prunes=got["pair_zero_prunes"],joint_calls=got["joint_calls"],joint_removed=got["joint_removed"],joint_zero_prunes=got["joint_zero_prunes"],joint_budget=got["joint_budget"],inherited_removed=got["inherited_removed"],inherited_restored=got["inherited_restored"],intersection_hits=got["intersection_hits"],joint_implication_hits=got["joint_implication_hits"],promoted_columns=got["promoted_columns"],demoted_columns=got["demoted_columns"],closure_rounds=got["closure_rounds"],closure_zero_prunes=got["closure_zero_prunes"],midpoint_zero_prunes=got["midpoint_zero_prunes"],midpoint_hidden_rows=got["midpoint_hidden_rows"],promoted_branch_nodes=got["promoted_branch_nodes"],tag_trial_log=got["tag_trial_log"],root_pair_checks=got["root_pair_checks"],root_pair_domains=got["root_pair_domains"],root_compatible_pairs=got["root_compatible_pairs"],root_pair_empty_tags=got["root_pair_empty_tags"],root_pair_unsupported_rows=got["root_pair_unsupported_rows"],root_pair_applied=got["root_pair_applied"],root_pair_restored=got["root_pair_restored"])
    smoke=[
        small_test([([0,2],[(0,1)]),([1,2],[(1,2)])],2,3,3,"same_secondary_reject"),
        small_test([([0,2],[(0,1)]),([1,3],[(1,2)])],2,4,3,"different_secondary_accept"),
        small_test([([0,2],[(0,1)]),([1,3],[(1,0)])],2,4,3,"cycle_reject"),
        small_test([([0],[(0,1)]),([1],[(1,2)])],2,4,3,"unused_secondary_accept"),
    ]
    smoke.extend([
        small_test([([0],[],0,3),([1],[],1,3)],2,2,3,"paired_empty_accept"),
        small_test([([0],[],0,3),([1],[],1,4)],2,2,3,"different_midpoint_reject"),
        small_test([([0],[],0,3),([1],[(0,1)])],2,2,3,"unpaired_midpoint_reject"),
        small_test([([0],[(0,1)],0,3),([1],[(1,0)],1,3)],2,2,3,"paired_cycle_reject"),
        small_test([([0],[(0,1)],0,3),([1],[(1,2)],1,3)],2,2,3,"paired_path_accept"),
        small_test([([0],[],0,3),([0],[],0,4),([1],[],1,4)],2,2,3,"paired_alternative_accept"),
    ])
    smoke.extend([
        small_test([([0],[],0,7),([0],[],0,8),([1],[],1,8),([1],[],1,9),([2],[(0,1)])],3,3,3,"tag_filtered_rollback"),
        small_test([([0,2],[],0,11),([0],[],0,12),([1,2],[],1,11),([1,2],[],1,12)],3,3,3,"tag_and_degree_rollback"),
        small_test([([0],[],0,19),([1],[],1,20),([2],[(0,1)]),([2],[(1,2)])],3,3,3,"tag_empty_column_prune"),
    ])
    rng=random.Random(61)
    for trial in range(64):
        nprimary=rng.randrange(2,5);ncols=nprimary+rng.randrange(1,4);ncomp=5
        rows=[]
        for _ in range(rng.randrange(3,10)):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(0,min(4,ncols)+1))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"random_%d"%trial))
    for trial in range(64):
        nprimary=4;ncols=5;ncomp=5
        rows=[([0,1],[(0,1)])]
        for half in (0,1):
            for j in range(rng.randrange(1,4)):
                cols=sorted({2+half,*rng.sample(range(2),rng.randrange(3))})
                edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(2))]
                rows.append((cols,edges,half,rng.randrange(3)))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"random_paired_%d"%trial))
    smoke.extend([
        small_test([([0],[(0,1)]),([1],[(1,2)]),([2],[(2,0)])],3,3,4,"cycle_lookahead_zero"),
        small_test([([0],[(0,1)]),([0],[(0,1)]),([1],[(1,2)]),([2],[(2,0)])],3,3,4,"duplicate_dead_state"),
        small_test([([0],[(0,1)]),([0],[(0,2)]),([1],[(1,2)]),([2],[(2,3)])],3,3,4,"partition_sensitive_cache"),
    ])
    smoke.extend([
        small_test([([0,1],[(0,1)])],2,2,3,"one_row_supports_both_domains"),
        small_test([([0,2],[(0,1)]),([1,2],[(1,2)])],2,3,3,"pair_secondary_conflict"),
        small_test([([0],[(0,1)]),([1],[(1,0)])],2,2,3,"pair_forest_conflict"),
        small_test([([0],[],0,7),([1],[],1,8),([1],[],1,7)],2,2,3,"pair_tag_support"),
        small_test([([0,3],[(0,1)]),([0,4],[(0,2)]),([1,3],[(1,3)]),([2,4],[(2,3)])],3,5,4,"pair_cascading_conflict"),
    ])
    assert any(t["pair_zero_prunes"]>0 for t in smoke) and any(t["pair_removed"]>0 for t in smoke)
    smoke.extend([
        small_test([([0],[(0,1)]),([1],[(1,2)]),([2],[(2,0)])],3,3,3,"joint_three_cycle"),
        small_test([([i,j],[(2*i,2*i+1)]) for i in range(3) for j in (3,4)],3,5,6,"joint_three_domain_hall_conflict"),
        small_test([([i,j],[(2*i,2*i+1)]) for i in range(3) for j in (3,4,5)],3,6,6,"joint_three_domain_hall_accept"),
        small_test([([0,1],[(0,1)]),([2],[(1,2)])],3,3,3,"joint_shared_row_accept"),
        small_test([([0],[(0,1)],0,7),([1],[(1,2)],1,7),([2],[(2,0)]),([2],[(2,3)])],3,3,4,"joint_half_union_cycle_alternative"),
    ])
    assert all(t["joint_zero_prunes"]>0 for t in smoke if t["name"] in ("joint_three_cycle","joint_three_domain_hall_conflict"))
    assert any(t["inherited_removed"]>0 for t in smoke), "persistent filter not exercised"
    for trial in range(48):
        nprimary=5;ncols=8;ncomp=7
        rows=[]
        for _ in range(10):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(4))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"inherited_random_%d"%trial))
    smoke.append(small_test([([0,5],[(0,1)]),([0,5],[(0,2)]),([1],[(3,4)]),([2],[(5,6)]),([3],[(7,8)]),([4,5],[(9,10)]),([4,6],[(9,11)])],5,7,12,"implied_secondary_conflict"))
    assert smoke[-1]["expected"] and smoke[-1]["intersection_hits"]>0, "implied-column control not exercised"
    for trial in range(24):
        nprimary=5;ncols=8;ncomp=7
        rows=[]
        for _ in range(10):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(4))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"intersection_random_%d"%trial))
    # Host 49021121027 failed before ownership or search: the old fixture
    # supplied zero edges to ordinary rows, which the parser rejects. Each
    # degree domain now has a nonempty edge on its own disjoint vertex pair.
    # This preserves the intended Hall-tight constraint and adds no cycles.
    # Independent local exhaustive check: 18 tuples on domains 0..3,
    # forced secondary columns {5,6,7}, 54 complete covers, none uses row 12.
    fixture=[([i,j],[(2*i,2*i+1)]) for i in range(3) for j in (5,6,7)]+[([3,j],[(6,7)]) for j in (8,9,10)]+[([4,j],[(8,9)]) for j in (5,11,12,13)]
    solutions=[ids for ids in itertools.combinations(range(len(fixture)),5) if valid_cover(fixture,ids,5)]
    assert len(solutions)==54 and all(12 not in ids for ids in solutions)
    smoke.append(small_test(fixture,5,14,10,"joint_forced_secondary_conflict"))
    assert smoke[-1]["expected"] and smoke[-1]["joint_implication_hits"]>0, "joint forced-column control not exercised"
    for trial in range(24):
        nprimary=5;ncols=9;ncomp=7
        rows=[]
        for _ in range(10):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(4))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"joint_implication_random_%d"%trial))
    assert len(smoke)==252
    hall_control=next(t for t in smoke if t["name"]=="joint_forced_secondary_conflict")
    assert hall_control["promoted_columns"]>0 and hall_control["closure_rounds"]>1
    for trial in range(24):
        nprimary=5;ncols=10;ncomp=8
        rows=[]
        for _ in range(11):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(4))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"promoted_closure_random_%d"%trial))
    assert len(smoke)==276
    assert next(t for t in smoke if t["name"]=="different_midpoint_reject")["midpoint_zero_prunes"]>0
    assert next(t for t in smoke if t["name"]=="paired_alternative_accept")["midpoint_hidden_rows"]>0
    smoke.append(small_test([([0],[(0,1)]),([1],[(1,2)]),([0],[],0,7),([1],[],1,8)],2,2,3,"optional_halves_no_false_prune"))
    smoke.append(small_test([([0],[],0,7),([1],[],1,7),([2],[],0,8),([2],[(0,1)])],3,3,3,"exclusive_anchor_extra_half_row"))
    for trial in range(24):
        rows=[]
        nprimary=4;ncols=7;ncomp=6
        for half in (0,1):
            for _ in range(3):
                cols=sorted({2+half,*rng.sample(range(2),rng.randrange(3)),*rng.sample(range(4,7),rng.randrange(2))})
                edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(2))]
                rows.append((cols,edges,half,rng.randrange(4)))
        rows.extend([([i],[(i,i+2)]) for i in range(2)])
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"midpoint_support_random_%d"%trial))
    assert len(smoke)==302
    # Both tag alternatives are represented in the catalogue. The first is
    # impossible because its half rows collide on an optional column; the
    # second is a valid complete cover. Small one-node slices exercise
    # deferred-tag accounting and subsequent exact replay.
    smoke.append(small_test([([0,2],[],0,3),([1,2],[],1,3),([0],[],0,4),([1],[],1,4)],2,3,3,"portfolio_later_tag_accept"))
    trials=smoke[-1]["tag_trial_log"]
    assert smoke[-1]["expected"] and any(t[0]==3 and t[2]=="EXHAUSTED" for t in trials)
    assert any(t[0]==4 and t[2]=="DEFERRED" for t in trials) and any(t[0]==4 and t[2]=="FOUND" for t in trials)
    smoke.append(small_test([([0],[(0,1)],0,3),([1],[(1,0)],1,3),([0],[(0,2)],0,4),([1],[(2,0)],1,4)],2,2,3,"portfolio_all_tags_dead"))
    assert not smoke[-1]["expected"] and {t[0] for t in smoke[-1]["tag_trial_log"] if t[2]=="EXHAUSTED"}=={3,4}
    for trial in range(24):
        nprimary=4;ncols=7;ncomp=6
        rows=[]
        for half in (0,1):
            for tag in (0,1):
                for _ in range(2):
                    cols=sorted({2+half,*rng.sample(range(2),rng.randrange(3)),*rng.sample(range(4,7),rng.randrange(2))})
                    edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(2))]
                    rows.append((cols,edges,half,tag))
        rows.extend([([i],[(i,i+2)]) for i in range(2)])
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"midpoint_portfolio_random_%d"%trial))
    assert len(smoke)==328
    # These tags come from the actual prior receipt, and all alternatives
    # remain admissible. Use legal half rows in a finite brute-force fixture.
    assert 12305 in exhausted_tags and 15171 in attempted_tags and 15171 not in exhausted_tags and 0 not in attempted_tags
    smoke.append(small_test([([0],[],0,12305),([1],[],1,12305),([0],[],0,15171),([1],[],1,15171),([0],[],0,0),([1],[],1,0)],2,2,3,"frontier_unvisited_first"))
    assert smoke[-1]["tag_trial_log"][0][0]==0
    smoke.append(small_test([([0],[],0,12305),([1],[],1,12305),([0],[],0,15171),([1],[],1,15171)],2,2,3,"frontier_deferred_before_diagnostic_exhausted"))
    assert smoke[-1]["tag_trial_log"][0][0]==15171
    smoke.append(small_test([([0],[],0,0),([1],[],1,0),([0],[(0,1)],0,1),([1],[(2,3)],1,1)],2,2,4,"frontier_longer_halves_first"))
    assert smoke[-1]["tag_trial_log"][0][0]==1
    assert len(smoke)==331
    # One optional-column collision removes one half row; an independent
    # two-edge physical cycle kills the other tag. A valid pair remains.
    smoke.append(small_test([([0,2],[],0,0),([0],[],0,0),([1,2],[],1,0),([0],[(0,1)],0,1),([1],[(1,0)],1,1)],2,3,3,"root_pair_partial_support"))
    q=smoke[-1]
    assert q["expected"] and (q["root_pair_checks"],q["root_pair_domains"],q["root_compatible_pairs"],q["root_pair_empty_tags"],q["root_pair_unsupported_rows"])==(3,2,1,1,3)
    for trial in range(12):
        rows=[]
        for tag in range(3):
            for half in (0,1):
                for k in range(2):
                    cols=sorted({half,*rng.sample(range(2,5),rng.randrange(3))})
                    edges=[tuple(rng.sample(range(6),2)) for _ in range(rng.randrange(3))]
                    rows.append((cols,edges,half,tag))
        good=dead=unsupported=0
        for tag in range(3):
            left=[i for i,r in enumerate(rows) if r[2:]==(0,tag)]
            right=[i for i,r in enumerate(rows) if r[2:]==(1,tag)]
            ok=[(i,j) for i in left for j in right if set(rows[i][0]).isdisjoint(rows[j][0]) and forest_ok(rows[i][1]+rows[j][1])]
            good+=len(ok);dead+=not ok
            unsupported+=len(left)+len(right)-len({i for p in ok for i in p})
        smoke.append(small_test(rows,2,5,6,"root_pair_random_%d"%trial))
        q=smoke[-1]
        assert (q["root_pair_checks"],q["root_pair_domains"],q["root_compatible_pairs"],q["root_pair_empty_tags"],q["root_pair_unsupported_rows"])==(12,3,good,dead,unsupported)
    assert len(smoke)==344
    smoke.append(small_test([([0],[(0,1)]),([0],[(0,1),(2,3)])],1,1,4,"long_row_first",True))
    assert smoke[-1]["row_ids"]==[1] and smoke[-1]["max_physical_edges"]==2 and smoke[-1]["ordered_branch_nodes"]==1
    for trial in range(24):
        nprimary=4;ncols=6;ncomp=6
        rows=[]
        if trial%2:
            for h in (0,1):
                for t in range(2):
                    rows.append((sorted({h,*rng.sample(range(2,6),rng.randrange(3))}),[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(3))],h,t))
            primary_pool=range(2,4)
        else: primary_pool=range(4)
        for k in range(5):
            cols=sorted({rng.choice(primary_pool),*rng.sample(range(4,6),rng.randrange(3))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,4))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"edge_priority_random_%d"%trial,True))
    assert len(smoke)==369
    # Verify that a high-coverage deferred tag beats both a lower-coverage
    # deferred tag and an unvisited tag. Legacy modes retain their old order.
    smoke.append(small_test([([0],[],0,13904),([1],[],1,13904),([0],[],0,13910),([1],[],1,13910),([0],[],0,0),([1],[],1,0)],2,2,3,"deep_frontier_higher_coverage",2))
    assert smoke[-1]["tag_trial_log"][0][0]==13904
    smoke.append(small_test([([0],[],0,14657),([1],[],1,14657),([0],[],0,0),([1],[],1,0)],2,2,3,"deep_frontier_unvisited_before_exhausted",2))
    assert smoke[-1]["tag_trial_log"][0][0]==0
    for trial in range(24):
        nprimary=4;ncols=6;ncomp=6
        rows=[]
        if trial%2:
            for h in (0,1):
                for t in range(2):
                    rows.append((sorted({h,*rng.sample(range(2,6),rng.randrange(3))}),[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(3))],h,t))
            primary_pool=range(2,4)
        else: primary_pool=range(4)
        for k in range(5):
            cols=sorted({rng.choice(primary_pool),*rng.sample(range(4,6),rng.randrange(3))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,4))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"scarcity_priority_random_%d"%trial,2))
    assert len(smoke)==395
    # Four disjoint mandatory domains compete for three exclusive pole tokens.
    # No pair or triple is deficient; the fourth produces the Hall obstruction.
    bad=[([i,4+t],[(2*i,2*i+1)]) for i in range(4) for t in range(3)]
    smoke.append(small_test(bad,4,7,8,"pole_hall_four_into_three",3))
    assert smoke[-1]["pole_hall_prunes"]>0
    good=[([i,4+t],[(2*i,2*i+1)]) for i in range(4) for t in range(4)]
    smoke.append(small_test(good,4,8,8,"pole_hall_four_into_four",3))
    assert smoke[-1]["pole_hall_calls"]>0
    # One row can satisfy multiple slots; it must not be counted twice.
    smoke.append(small_test([([0,1,3],[(0,1)]),([2,4],[(2,3)])],3,5,4,"pole_hall_shared_row_not_double_counted",3))
    for trial in range(24):
        nprimary=4;ncols=7;ncomp=8
        rows=[]
        for i in range(9):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(3))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"pole_hall_random_%d"%trial,3))
    assert len(smoke)==422
    # Exact full-cover fixtures plus independent enumeration of matching supports.
    smoke.append(small_test(good,4,8,8,"matching_all_tokens_compulsory",4))
    assert smoke[-1]["matching_forced"]>=4 and smoke[-1]["matching_replays"]>0
    unsupported=[([i,t],[(2*i,2*i+1)]) for i,ts in enumerate(((3,4),(3,),(4,5))) for t in ts]
    smoke.append(small_test(unsupported,3,6,6,"matching_unsupported_edges",4))
    assert smoke[-1]["matching_removed"]>=2 and smoke[-1]["matching_replays"]>0
    freechain=[([i,t],[(2*i,2*i+1)]) for i,ts in enumerate(((3,4),(4,5),(5,6))) for t in ts]
    smoke.append(small_test(freechain,3,7,6,"matching_free_alternating_chain",4))
    assert smoke[-1]["matching_replays"]>0
    cyclefree=[([i,t],[(2*i,2*i+1)]) for i,ts in enumerate(((3,4),(3,4),(5,6))) for t in ts]
    smoke.append(small_test(cyclefree,3,7,6,"matching_cycle_and_free_component",4))
    assert smoke[-1]["matching_forced"]>=2 and smoke[-1]["matching_replays"]>0
    smoke.append(small_test(bad,4,7,8,"matching_deficient",4))
    assert smoke[-1]["pole_hall_prunes"]>0
    smoke.append(small_test([([0,1,3],[(0,1)]),([2,4],[(2,3)])],3,5,4,"matching_shared_row",4))
    for trial in range(24):
        nprimary=4;ncols=8;ncomp=8
        rows=[]
        for i in range(10):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(3))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"matching_support_random_%d"%trial,4))
    assert len(smoke)==452
    # Fourth domain overlaps the first, and has an outside row using a token
    # reserved by the first two. A valid solution survives the removal.
    reserved=[([0,4],[(0,1)]),([0,5],[(0,1)]),([1,4],[(2,3)]),([1,5],[(2,3)]),([2,6],[(4,5)]),([0,3,5],[(0,1),(6,7)]),([3,4],[(6,7)]),([3,7],[(6,7)])]
    smoke.append(small_test(reserved,4,8,8,"hall_reserved_token_outside_domain",5))
    assert smoke[-1]["reservation_removed"]>0
    smoke.append(small_test(reserved[:-1],4,8,8,"hall_reserved_token_overlap_alternative",5))
    for trial in range(28):
        nprimary=4;ncols=8;ncomp=8
        rows=[]
        for i in range(11):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(3))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"hall_reservation_random_%d"%trial,5))
    assert len(smoke)==482
    # Disjoint mandatory anchors with distinct pole tokens but only two projected tokens.
    degree_bad=[([i,t,5+i],[(2*i,2*i+1)]) for i in range(3) for t in (3,4)]
    smoke.append(small_test(degree_bad,3,8,6,"degree_projection_deficient",6))
    assert smoke[-1]["degree_hall_prunes"]>0 and not smoke[-1]["expected"]
    degree_good=[([i,t,6+i],[(2*i,2*i+1)]) for i,ts in enumerate(((3,4),(3,),(4,5))) for t in ts]
    smoke.append(small_test(degree_good,3,9,6,"degree_projection_support",6))
    assert smoke[-1]["degree_hall_replays"]>0 and smoke[-1]["degree_hall_removed"]>0 and smoke[-1]["expected"]
    for trial in range(28):
        nprimary=4;ncols=10;ncomp=8
        rows=[]
        for i in range(12):
            cols=sorted({rng.randrange(nprimary),*rng.sample(range(ncols),rng.randrange(4))})
            edges=[tuple(rng.sample(range(ncomp),2)) for _ in range(rng.randrange(1,3))]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"degree_projection_random_%d"%trial,6))
    assert len(smoke)==512
    rank_bad=[([0,1],[(0,1)]),([2,3],[(0,1)])]
    smoke.append(small_test(rank_bad,4,4,3,"rank_deficient_union",7))
    assert smoke[-1]["rank_enabled"] and smoke[-1]["rank_prunes"]>0 and not smoke[-1]["expected"]
    rank_good=[([0,1],[(0,1)]),([2,3],[(1,2)])]
    smoke.append(small_test(rank_good,4,4,3,"rank_sufficient_union",7))
    assert smoke[-1]["rank_enabled"] and smoke[-1]["rank_calls"]>0 and smoke[-1]["expected"]
    rank_rng=random.Random(801)
    for trial in range(28):
        nprimary=6;ncols=9;ncomp=6
        rows=[]
        for i in range(11):
            k=rank_rng.choice((1,1,2))
            cols=sorted(rank_rng.sample(range(nprimary),2*k)+rank_rng.sample(range(nprimary,ncols),rank_rng.randrange(2)))
            edges=[tuple(rank_rng.sample(range(ncomp),2)) for _ in range(k)]
            rows.append((cols,edges))
        smoke.append(small_test(rows,nprimary,ncols,ncomp,"rank_random_%d"%trial,7))
        assert smoke[-1]["rank_enabled"]
    assert len(smoke)==542
    local_bad=[([0],[(0,1)]),([1],[(0,1)]),([2],[(2,3)])]
    smoke.append(small_test(local_bad,3,3,4,"domain_prefix_rank_deficient",8))
    assert smoke[-1]["local_rank_enabled"] and smoke[-1]["local_rank_prunes"]>0 and not smoke[-1]["expected"]
    local_good=[([0],[(0,1)]),([1],[(1,2)]),([2],[(2,3)])]
    smoke.append(small_test(local_good,3,3,4,"domain_prefix_rank_sufficient",8))
    assert smoke[-1]["local_rank_calls"]>0 and smoke[-1]["expected"]
    local_rng=random.Random(811)
    for trial in range(28):
        rows=[]
        for i in range(11):
            k=local_rng.choice((1,1,2))
            cols=sorted(local_rng.sample(range(6),2*k)+local_rng.sample(range(6,9),local_rng.randrange(2)))
            edges=[tuple(local_rng.sample(range(6),2)) for _ in range(k)]
            rows.append((cols,edges))
        smoke.append(small_test(rows,6,9,6,"domain_rank_random_%d"%trial,8))
        assert smoke[-1]["local_rank_enabled"]
    assert len(smoke)==572
    # Exhaustive subset oracle: tight prefix of two triangle edges, then
    # rows mixing an edge in the triangle with an independent outside edge.
    # An outside edge alone cannot rescue a row closing a contracted cycle.
    tight_bad=[([0],[(0,1)]),([0],[(1,2)]),([1],[(0,2)]),([1],[(1,2)]),([2],[(0,2),(2,3)]),([2],[(0,1),(3,4)])]
    smoke.append(small_test(tight_bad,3,3,5,"tight_prefix_no_compatible_next_row",9))
    assert not smoke[-1]["expected"] and smoke[-1]["tight_rank_enabled"]
    tight_good=tight_bad+[([2],[(2,3),(3,4)])]
    smoke.append(small_test(tight_good,3,3,5,"tight_prefix_compatible_next_row",9))
    assert smoke[-1]["expected"] and smoke[-1]["tight_rank_enabled"]
    tight_rng=random.Random(821)
    for trial in range(28):
        rows=[]
        for i in range(11):
            k=tight_rng.choice((1,1,2))
            cols=sorted(tight_rng.sample(range(6),2*k)+tight_rng.sample(range(6,9),tight_rng.randrange(2)))
            edges=[tuple(tight_rng.sample(range(6),2)) for _ in range(k)]
            rows.append((cols,edges))
        smoke.append(small_test(rows,6,9,6,"tight_rank_random_%d"%trial,9))
        assert smoke[-1]["tight_rank_enabled"]
    assert len(smoke)==602
    # Positive-slack controls: the first two domains span rank three
    # while requiring two edges, so a two-edge next row with zero rank
    # gain is impossible, but one with gain one can remain feasible.
    slack_bad=[([0],[(0,1)]),([0],[(1,2)]),([1],[(2,3)]),([1],[(1,2)]),([2],[(0,2),(1,3)]),([2],[(0,3),(1,2)]),([2],[(0,1),(2,3)])]
    smoke.append(small_test(slack_bad,3,3,5,"positive_slack_unsupported_rows",10))
    assert not smoke[-1]["expected"] and smoke[-1]["slack_rank_enabled"]
    slack_good=slack_bad+[([2],[(0,2),(3,4)])]
    smoke.append(small_test(slack_good,3,3,5,"positive_slack_supported_row",10))
    assert smoke[-1]["expected"] and smoke[-1]["slack_rank_enabled"]
    slack_rng=random.Random(830)
    for trial in range(28):
        rows=[]
        for i in range(11):
            k=slack_rng.choice((1,1,2))
            cols=sorted(slack_rng.sample(range(6),2*k)+slack_rng.sample(range(6,9),slack_rng.randrange(2)))
            edges=[tuple(slack_rng.sample(range(6),2)) for _ in range(k)]
            rows.append((cols,edges))
        smoke.append(small_test(rows,6,9,6,"slack_rank_random_%d"%trial,10))
        assert smoke[-1]["slack_rank_enabled"]
    assert len(smoke)==632
    # Independent exhaustive-prefix oracle. This also checks lifted minima,
    # not just the zero-slack special case. It was first run locally with
    # the same seed and counts; no cap candidate search is performed here.
    def graphic_rank(n,es):
        p=list(range(n));r=0
        def f(x):
            while p[x]!=x:x=p[x]
            return x
        for a,b in es:
            a,b=f(a),f(b)
            if a!=b:p[a]=b;r+=1
        return r
    rng= random.Random(831)
    trials=prunes=improved=lift=0
    for _ in range(15000):
        n=rng.randrange(4,9);ds=[]
        for j in range(rng.randrange(2,5)):
            ds.append([tuple(tuple(rng.sample(range(n),2)) for _ in range(rng.randrange(1,4))) for i in range(rng.randrange(1,5))])
        base_edges=[]
        for k in range(rng.randrange(3)):
            e=tuple(rng.sample(range(n),2))
            if graphic_rank(n,base_edges+[e])==len(base_edges)+1:base_edges.append(e)
        prefix=[];m=0
        for j,d in enumerate(ds):
            rp=graphic_rank(n,base_edges+prefix)-len(base_edges)
            if rp<m:break
            kept=[]
            for row in d:
                r=graphic_rank(n,base_edges+prefix+list(row))-len(base_edges)
                if m+len(row)>r:
                    prunes+=1
                    if rp>m:improved+=1
                    for ch in itertools.product(*ds[:j]):
                        es=base_edges+[e for t in ch for e in t]+list(row)
                        assert graphic_rank(n,es)<len(es)
                else:kept.append(row)
                trials+=1
            if not kept:break
            mm=min(map(len,kept));lift+=mm>min(map(len,d));m+=mm
            prefix.extend(e for t in d for e in t)
    slack_oracle=dict(row_checks=trials,unsupported=prunes,positive_slack_unsupported=improved,minimum_increases=lift)
    assert slack_oracle==dict(row_checks=91905,unsupported=33582,positive_slack_unsupported=10001,minimum_increases=442)
    # Re-run the previous controls, then test the supported-only union mode.
    filtered_bad=[([0],[(0,1)]),([1],[(0,1),(2,3)]),([1],[(1,2)]),([2],[(0,2)])]
    smoke.append(small_test(filtered_bad,3,3,5,"filtered_union_reject",11))
    assert not smoke[-1]["expected"] and smoke[-1]["filtered_rank_enabled"]
    filtered_good=filtered_bad+[([2],[(3,4)])]
    smoke.append(small_test(filtered_good,3,3,5,"filtered_union_accept",11))
    assert smoke[-1]["expected"] and smoke[-1]["filtered_rank_enabled"]
    filtered_rng=random.Random(840)
    for trial in range(28):
        rows=[]
        for i in range(11):
            k=filtered_rng.choice((1,1,2))
            cols=sorted(filtered_rng.sample(range(6),2*k)+filtered_rng.sample(range(6,9),filtered_rng.randrange(2)))
            edges=[tuple(filtered_rng.sample(range(6),2)) for _ in range(k)]
            rows.append((cols,edges))
        smoke.append(small_test(rows,6,9,6,"filtered_rank_random_%d"%trial,11))
        assert smoke[-1]["filtered_rank_enabled"]
    assert len(smoke)==662
    # Independent exhaustive oracle: retain only supported rows in the union.
    # All completions remain represented by induction. The test intentionally
    # permits all slack levels; the candidate solver conservatively uses 0..2.
    rng=random.Random(841)
    checks=removed=shrinks=bad=0
    for _ in range(5000):
        n=rng.randrange(4,9)
        ds=[[tuple(tuple(rng.sample(range(n),2)) for _ in range(rng.randrange(1,4))) for i in range(rng.randrange(1,5))] for j in range(rng.randrange(2,5))]
        base_edges=[]
        for k in range(rng.randrange(3)):
            e=tuple(rng.sample(range(n),2))
            if graphic_rank(n,base_edges+[e])==len(base_edges)+1:base_edges.append(e)
        prefix=[];m=0
        for j,d in enumerate(ds):
            rp=graphic_rank(n,base_edges+prefix)-len(base_edges)
            if rp<m:break
            kept=[]
            for row in d:
                checks+=1
                r=graphic_rank(n,base_edges+prefix+list(row))-len(base_edges)
                if m+len(row)>r:
                    removed+=1
                    for ch in itertools.product(*ds[:j]):
                        es=base_edges+[e for t in ch for e in t]+list(row)
                        assert graphic_rank(n,es)<len(es)
                else:kept.append(row)
            if not kept:break
            m+=min(map(len,kept))
            all_union=prefix+[e for t in d for e in t]
            supported_union=prefix+[e for t in kept for e in t]
            r0=graphic_rank(n,base_edges+all_union)
            r1=graphic_rank(n,base_edges+supported_union)
            if r1<r0:shrinks+=1
            prefix=supported_union
            if r1-len(base_edges)<m:
                bad+=1
                for ch in itertools.product(*ds[:j+1]):
                    es=base_edges+[e for t in ch for e in t]
                    assert graphic_rank(n,es)<len(es)
                break
    filtered_oracle=dict(checks=checks,removed=removed,rank_shrinks=shrinks,deficient_filtered_prefixes=bad)
    assert filtered_oracle==dict(checks=29974,removed=11150,rank_shrinks=1103,deficient_filtered_prefixes=0)
    assert all(t["root_pair_applied"]==t["root_pair_restored"] for t in smoke if not t["expected"])

    assert all(t["promoted_columns"]==t["demoted_columns"] for t in smoke if not t["expected"])
    dependency_preflight=dict(compiler=compiler,compiler_version=version,archived_cpp_sha256=sha(raw),source_sha256=sha(cppsrc.read_bytes()),binary_sha256=binary_sha,controls=smoke,slack_oracle=slack_oracle,filtered_oracle=filtered_oracle,actual_receipts=actual_receipts,predecessor_checkpoint=BASE)
    print("DEPENDENCY_PREFLIGHT="+json.dumps(dependency_preflight,sort_keys=True),flush=True)
    oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),True)
    generation=None;checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261213-c96-filtered-rank-84"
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
        write(out/"receipt-reconciliation.json",dict(audit_commit="05f5874a776612ab84cf53c4d35d9d7fac9feff6",audit_run=49126442544,manifest_sha256=audit_digest,checkpoint=BASE,rows=audit_rows))
        shutil.copyfile(__file__,out/"guarded-runner.py")
        shutil.copyfile(cppsrc,out/"secondary-row-dlx.cpp")
        class Budget(Exception):pass
        dest=out/"unfixed-C96-core5-filtered-rank"
        info=dict(C=96,shift=20,sink=30,core_id=5,mask=0,solver=solver_tag,source_sha256=sha(pathlib.Path(__file__).read_bytes()),exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,full_problem_solved=False,independent_external_review=False,graph_sha256=prev54["automata_sha256"],model_description_sha256=prev54["new_model_description_sha256"],predecessor_model_sha256=prev83["new_model_description_sha256"],predecessor_catalogue_sha256=prev83["catalogue_sha256"],predecessor_cpp_sha256=prev83["cpp_source_sha256"],tag_slice_nodes=2048,degree_projection_min_physical_edges=24,domain_rank_min_physical_edges=16,domain_rank_max_groups=16,domain_rank_max_raw_domain=16,global_rank_enabled=False,tag_order="unvisited first then unfinished then diagnostic exhaustions, all retained",tight_rank_contraction_support=True,rank_slack_support_max=2,rank_slack_supported_minima=True,supported_only_prefix_union=True,prior_tag_outcomes=dict(exhausted=counts83["EXHAUSTED"],deferred=counts83["DEFERRED"],interrupted=counts83["BUDGET"],unvisited=3078-len(latest_outcomes83)),root_pair_budget=2000000,pole_hall_max_raw_domain=16,pole_hall_max_groups=16,value_order="unchanged generation76 scarcity and edge ordering",matching_support="Unchanged exact pole matching and reservation; secondary-column projection postponed until 24 physical edges on full catalogue. Tiny correctness controls keep projection enabled.",audit_manifest_sha256=audit_digest)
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
                diagrams.append(dict(S=S,n=n,ids=ids,groups=groups,edges=edges,rows=independent,sums=[v for ls in layers for v in ls]))
                stats.append(dict(S=S,arcs=len(ids),states=n,transitions=len(expected),neutral_rows=independent))
                renew_if_due()
            assert seen==set(range(len(arcs))) and len(diagrams)==161
            totals=dict(poles=len(diagrams),arcs=len(seen),states=sum(x["states"] for x in stats),transitions=sum(x["transitions"] for x in stats),neutral_rows_including_empty=sum(x["neutral_rows"] for x in stats))
            assert totals==dict(poles=161,arcs=2229,states=129117,transitions=195979,neutral_rows_including_empty=1066919)
            write(out/"independent-graph-replay.json",dict(totals=totals,per_pole=stats,graph_sha256=info["graph_sha256"],model_description_sha256=info["model_description_sha256"]))
            info["graph_replay"]=totals
            stage="factorized_exact_path_catalogue"
            # Each full S92 path crosses exactly one midpoint state. The two
            # half rows cover disjoint pole spans. Selecting one prefix and
            # one suffix with the same state is equivalent to selecting one
            # full neutral row, including the empty row. A cycle in either
            # half is impossible in a forest; cross-half cycles are rejected
            # by the same rollback union-find used for all ordinary rows.
            tails=sorted(outs);heads=sorted(ins)
            ti={a:i for i,a in enumerate(tails)};hi={b:i+len(tails) for i,b in enumerate(heads)}
            degree_columns=len(tails)+len(heads)
            assert degree_columns==154
            nprimary=degree_columns+2
            ncols=nprimary+len(diagrams)
            edgecomp=[(comp[a],comp[b]) for a,b in arcs]
            assert len(set(edgecomp))==len(edgecomp)
            arc_cols=[(ti[a],hi[b]) for a,b in arcs]
            id_by_comp={e:i for i,e in enumerate(edgecomp)}
            rows=0;links=0;visits=0
            catalogue_stats=[];split_stats=None
            deadline=monotonic()+240
            body=out/"row-catalogue.body"
            def timecheck():
                if monotonic()>=deadline:raise Budget("240 second factorized MDD path catalogue budget")
                renew_if_due()
            with body.open("w") as f:
                for pole,d in enumerate(diagrams):
                    succ=[[] for _ in range(d["n"])]
                    weights={}
                    L=math.lcm(*(abs(arcs[i][1]-arcs[i][0]) for i in d["ids"]))
                    for g,es in zip(d["groups"],d["edges"]):
                        labels={1<<c:(d["ids"][j] if j>=0 else -1) for c,j in g}
                        for u,bit,v in es:succ[u].append((v,labels[bit]))
                        for i in labels.values():
                            if i>=0:
                                a,b=arcs[i];assert a+b==d["S"] and L%abs(b-a)==0
                                weights[i]=L//(b-a)
                    chosen=[]
                    def tick():
                        global visits
                        visits+=1
                        if visits%8192==0:timecheck()
                    def emit(half,tag,extra):
                        global rows,links
                        columns=[c for i in chosen for c in arc_cols[i]]
                        assert len(columns)==len(set(columns))
                        edges=[edgecomp[i] for i in chosen]
                        if not forest_ok(edges):return False
                        columns.append(extra)
                        links+=len(columns)
                        if links>48000000:raise Budget("48 million sparse link budget")
                        f.write(" ".join(map(str,[len(columns),len(edges),half,tag,*columns,*(a for e in edges for a in e)]))+"\n")
                        rows+=1
                        return True
                    if d["S"]!=92:
                        counter=[0,0,0,0]
                        def visit(u):
                            tick()
                            if u==d["n"]-1:
                                counter[0]+=1
                                if not chosen:
                                    counter[1]+=1;return
                                assert sum(weights[i] for i in chosen)==0
                                counter[3 if emit(-1,-1,nprimary+pole) else 2]+=1
                                return
                            for v,i in succ[u]:
                                if i>=0:chosen.append(i)
                                visit(v)
                                if i>=0:chosen.pop()
                        visit(0)
                        assert counter[0]==d["rows"] and counter[1]==1 and counter[0]==sum(counter[1:])
                        catalogue_stats.append(dict(S=d["S"],paths=counter[0],empty=counter[1],cycle_rejected=counter[2],rows=counter[3]))
                    else:
                        assert d["rows"]==726662
                        forward=[0]*d["n"];forward[0]=1
                        for es in d["edges"]:
                            for u,bit,v in es:forward[v]+=forward[u]
                        backward=[0]*d["n"];backward[-1]=1
                        for es in reversed(d["edges"]):
                            for u,bit,v in es:backward[u]+=backward[v]
                        assert forward[-1]==backward[0]==d["rows"]
                        choices=[]
                        for k in range(1,len(d["edges"])):
                            mid=sorted({v for u,bit,v in d["edges"][k-1]})
                            assert all(forward[u] and backward[u] for u in mid)
                            assert sum(forward[u]*backward[u] for u in mid)==d["rows"]
                            choices.append((sum(forward[u]+backward[u] for u in mid),k,mid))
                        cost,split,mid=min(choices)
                        assert cost<d["rows"]
                        mids=set(mid)
                        counts={u:[0,0,0,0] for u in mid}
                        def prefix(u):
                            tick()
                            if u in mids:
                                counts[u][0]+=1
                                assert sum(weights[i] for i in chosen)==d["sums"][u]
                                if emit(0,u,degree_columns):counts[u][2]+=1
                                return
                            for v,i in succ[u]:
                                if i>=0:chosen.append(i)
                                prefix(v)
                                if i>=0:chosen.pop()
                        prefix(0)
                        def suffix(u,tag):
                            tick()
                            if u==d["n"]-1:
                                counts[tag][1]+=1
                                assert sum(weights[i] for i in chosen)==-d["sums"][tag]
                                if emit(1,tag,degree_columns+1):counts[tag][3]+=1
                                return
                            for v,i in succ[u]:
                                if i>=0:chosen.append(i)
                                suffix(v,tag)
                                if i>=0:chosen.pop()
                        for u in mid:suffix(u,u)
                        assert all(counts[u][:2]==[forward[u],backward[u]] for u in mid)
                        assert sum(c[0]*c[1] for c in counts.values())==d["rows"]
                        assert sum(c[0]+c[1] for c in counts.values())==cost
                        admitted=sum(c[2]+c[3] for c in counts.values())
                        split_stats=dict(S=92,split_layer=split,midpoint_states=len(mid),original_full_paths=d["rows"],unfiltered_half_rows=cost,admitted_half_rows=admitted,per_state=[dict(state=u,signed_sum=str(d["sums"][u]),prefixes=counts[u][0],suffixes=counts[u][1],prefixes_admitted=counts[u][2],suffixes_admitted=counts[u][3]) for u in mid])
                        catalogue_stats.append(dict(S=92,paths=d["rows"],factorized=True,rows=admitted))
                    timecheck()
                    write(out/"catalogue-progress.json",dict(poles=catalogue_stats,split=split_stats,rows=rows,links=links,visits=visits,complete=False))
            assert split_stats and len(catalogue_stats)==161 and sum(r["paths"] for r in catalogue_stats)==1066919
            assert sum(r["rows"] for r in catalogue_stats)==rows
            assert sum(r["rows"] for r in catalogue_stats if r["S"]!=92)==1066364-726661
            cat=out/"row-catalogue.txt"
            with cat.open("wb") as f,body.open("rb") as src:
                f.write(f"{nprimary} {ncols} {nc} {rows}\n".encode())
                shutil.copyfileobj(src,f)
            body.unlink()
            info.update(factorized_catalogue_complete=True,catalogue_sha256=sha(cat.read_bytes()),solver_rows=rows,neutral_paths=1066919,split_pole=92,split_layer=split_stats["split_layer"],midpoint_states=split_stats["midpoint_states"],admitted_half_rows=split_stats["admitted_half_rows"],sparse_links=links,catalogue_visits=visits,catalogue_seconds=monotonic()-(deadline-240),cpp_source_sha256=sha(cppsrc.read_bytes()),cpp_binary_sha256=binary_sha)
            write(out/"catalogue-progress.json",dict(poles=catalogue_stats,split=split_stats,rows=rows,links=links,visits=visits,complete=True,catalogue_sha256=info["catalogue_sha256"]))
            write(dest.with_suffix(".model.json"),dict(C=96,arcs=arcs,components=desc["components"],starts=starts,ends=ends,nprimary=nprimary,ncols=ncols,rows=rows,links=links,catalogue_sha256=info["catalogue_sha256"],graph_sha256=info["graph_sha256"],split=split_stats,semantics="The 154 directed degree slots are covered exactly once. Ordinary poles have at most one complete nonempty neutral row; S92 has two mandatory half rows with identical midpoint tags, representing all full paths including empty. The exact degree constraints and rollback union-find reject all physical cycles."))
            info["new_model_description_sha256"]=sha(dest.with_suffix(".model.json").read_bytes())
            assert info["catalogue_sha256"]==prev60["catalogue_sha256"] and rows==prev60["solver_rows"] and links==prev60["sparse_links"], "Frozen factorized catalogue changed"
            stage="compiled_filtered_rank_sparse_exact_cover"
            renew_if_due()
            try:
                run=subprocess.run([str(exe),str(cat),"240","0","0","11"],env=env,check=False,capture_output=True,text=True,timeout=285)
            except subprocess.TimeoutExpired:
                raise Budget("compiled search process exceeded 285-second outer budget")
            (out/"search.stdout").write_text(run.stdout);(out/"search.stderr").write_text(run.stderr)
            assert run.returncode==0,("compiled search failed",run.returncode)
            result=json.loads(run.stdout)
            assert result["status"] in ("FOUND","EXHAUSTED","BUDGET") and result["filtered_rank_enabled"] and result["slack_rank_enabled"] and result["tight_rank_enabled"] and result["local_rank_enabled"] and not result["rank_enabled"]
            info.update(status=result["status"],search=result)
            candidate=None
            if result["status"]=="FOUND":
                wanted=set(result["row_ids"])
                assert len(wanted)==len(result["row_ids"]) and wanted<=set(range(rows))
                used=[];candidate=[];selected_tags=[]
                with cat.open() as f:
                    assert list(map(int,f.readline().split()))==[nprimary,ncols,nc,rows]
                    for k,line in enumerate(f):
                        if k not in wanted:continue
                        z=list(map(int,line.split()));ncol,nedge,half,tag=z[:4]
                        cols=z[4:4+ncol];pairs=z[4+ncol:]
                        if half>=0:selected_tags.append((half,tag))
                        assert len(pairs)==2*nedge
                        used.extend(cols)
                        candidate.extend(id_by_comp[tuple(pairs[i:i+2])] for i in range(0,len(pairs),2))
                assert sorted(h for h,t in selected_tags)==[0,1] and len({t for h,t in selected_tags})==1
                assert len(used)==len(set(used)) and set(range(nprimary))<=set(used)
                assert len(candidate)==77 and len(set(candidate))==77
                assert forest_ok([edgecomp[i] for i in candidate])
                write(out/"selected-row-ids.json",result["row_ids"])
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
        state["latest_C96_filtered_rank_results"]="cap-search/successor-20261213-c96-filtered-rank-84/results.json"
        state["upper_cap_found"]=info["exact_upper_verified"]
        state["next"]=("Verify actual exported proof with current stock official checker and independent same-bytes review." if info["cap_full_replay"] else "Find all48 compatible lower witnesses and Q orbit checks for the exact upper cap." if info["exact_upper_verified"] else "Compare supported-union tightening and search progress; if still low coverage, select a fresh geometry using archived receipt census. BUDGET is not an exclusion.")
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="## C96 supported-only graphic-prefix union\n\nGeneration 83 released at ab85bcda6816e56319cc4d4789720d1f49af5efd after successful run 49177697992: 182135 nodes, 21731 slack-rank removals (8035 positive-slack), 4150 slack-rank prunes, 1553 lifted minima, 40/77 physical edges. 91 new midpoint tags, including four diagnostic exhaustions; cumulative 2054/3078 visited, 632 diagnostic exhaustions. Both exact receipts agree. Reconcile all 276 actual historical receipts before claim. For disjoint mandatory domains, each earlier supported domain union contains every edge used by any feasible completion. The prefix minimum m lower-bounds their total selected edges. For a row R, m+|R| > rank(U union R) excludes R; consequently its edges may be omitted from U for subsequent domains. Induction preserves all feasible completions. The supported union has no larger graphic rank than the original relaxed union; tightening can expose additional obstructions. The code skips only rows rejected within the current domain, uses deferred reversible removals, and preserves the supported minimum and exact degree, tag and cycle constraints. Independent local exhaustive oracle checked 29974 rows, 11150 unsupported rows and 1103 strict rank shrink events; hosted replay and 30 extra solver controls required. Keep slack bound 0..2 and 240-second budget, prioritize unvisited tags. No external independent review or formal exclusion is claimed.\n\n"+json.dumps(info,indent=2)+"\n\nNext: "+state["next"]+"\n"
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
        git(research,"commit","-q","-m","Search C96 with supported-only graphic-prefix union")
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
