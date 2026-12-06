"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="20efcc5c3698ecbb6a0f451ade115d79ff1e0f54"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
OLD_CHECKPOINT={"commit":BASE,"path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261206t0850z/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261206t1225z-hall-residual"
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
    if refmap.get(known)!="4c7526068458e96c35fbaf01b305277047e1f297" or refmap.get("refs/heads/research/math-fleet/w09")!=PARENT or any(ref.startswith("refs/heads/research/agent-claims-host-w09-") and ref>known for ref in refmap):
        raise RuntimeError("New or changed W09 continuation ref")
    if claim:
        support_known="refs/heads/research/mo316208-cap-host-20261205t1419z"
        support_this="refs/heads/research/mo316208-cap-host-20261205t1549z"
        support_refs=git(opsdir,"ls-remote","--heads","origin","refs/heads/research/mo316208-cap-host-*").stdout.splitlines()
        assert all(ref in (support_known,support_this) for sha,ref in (line.split() for line in support_refs))
        import urllib.parse
        earlier=api("actions/runs?branch="+urllib.parse.quote(support_known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in earlier):raise RuntimeError("Overlapping queued support host")
        own_runs=api("actions/runs?branch="+urllib.parse.quote(support_this.removeprefix("refs/heads/"),safe="")+"&per_page=30")["workflow_runs"]
        if any(w["status"]!="completed" and str(w["id"])!=os.environ["GITHUB_RUN_ID"] for w in own_runs):
            raise RuntimeError("Overlapping same-host continuation")
        runs=api("actions/runs?branch="+urllib.parse.quote(known.removeprefix("refs/heads/"),safe="")+"&per_page=10")["workflow_runs"]
        if any(w["status"]!="completed" for w in runs):raise RuntimeError("Overlapping queued W09 continuation")
    record=ops["tasks"][KEY]
    if claim:
        if live(record,now) or record["expires_at"] is not None or record["generation"]!=11 or record["checkpoint"]!=OLD_CHECKPOINT:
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
    (tmp/"agent_claims.py").write_bytes(planner)
    print("PLANNER_SHA256="+sha(planner),flush=True)
    git(research,"fetch","--no-tags","--depth=30","origin","refs/heads/"+OLD_BRANCH)
    assert git(research,"rev-parse","FETCH_HEAD").stdout.strip()==BASE
    git(research,"checkout","--detach",BASE)
    git(research,"merge-base","--is-ancestor","f17518687fe76be12f8fdac5279572f541abf5ce",BASE)
    history=git(research,"log","--reverse","--format=%H %s","--name-status","f17518687fe76be12f8fdac5279572f541abf5ce.."+BASE).stdout
    root=research/DIR
    state=json.loads((root/"STATE.json").read_text())
    assert state["canonical_statement_blob"]=="ccbeb62b02bc08dac572c0ae55fe2260a2d369db" and not state["upper_cap_found"]
    # Full source and receipt manifest from frozen Git bytes, not a mutable checkout.
    deps={}
    for p in sorted(root.rglob("*")):
        if p.is_file() and (p.suffix in (".py",".cpp") or "receipt" in p.name or "results.json"==p.name or p.name in ("large-row-attempts.json","residual-support.json","MANIFEST.json","PACKED.json","controls.json","frozen-inputs.json") or p.name.endswith(".selected.json") or p.name.endswith(".md") or p.name.endswith(".json") and any(d in p.parts for d in ("allowed-upper","triage-upper","cap-prefix-review"))):
            rel=str(p.relative_to(research));raw=p.read_bytes()
            assert git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
            deps[rel]=sha(raw)
            if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
                v=json.loads(raw)
                records=v if isinstance(v,list) else [v]
                for rec in records:
                    if isinstance(rec,dict):assert not rec.get("exact_upper_verified",False) and not rec.get("cap_full_replay",False)
    print("FROZEN_INPUTS="+str(len(deps)),flush=True)
    binary=tmp/"row_dlx"
    subprocess.run([sys.executable,"-c","import numpy, scipy; print(numpy.__version__,scipy.__version__)"],check=True,env=env)
    assert shutil.which("g++")
    subprocess.run(["g++","-O3","-std=c++17",str(root/"cap-search/row-dlx/row_dlx.cpp"),"-o",str(binary)],check=True,env=env,timeout=30)
    generation=None;checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261206t1225z"
        out.mkdir(exist_ok=False)
        claim_time=monotonic()
        def renew_if_due():
            global claim_time
            if monotonic()-claim_time>=420:
                receipt=transition("heartbeat")
                with (out/"heartbeats.jsonl").open("a") as f: f.write(json.dumps(receipt)+"\n")
                claim_time=monotonic()
        (out/"history.txt").write_text(history)
        (out/"claim.json").write_text(json.dumps(claim,indent=2)+"\n")
        (out/"frozen-inputs.json").write_text(json.dumps(deps,indent=2)+"\n")
        # Distinct experiment: re-enumerate pole subsets only in a residual
        # graph after freezing independently verified neutral rows. Every
        # remaining pole sum is zero because the frozen rows are neutral.
        import collections, fractions, signal, importlib.util
        sys.path.insert(0,str(root/"cap-search/row-dlx"))
        import run as native
        import mixed_odd
        from tile_cap_search import compatible_with_chains
        adic_file=root/"cap-search/successor-20261205t1806z/primitive_pole_mitm_adic.py"
        spec=importlib.util.spec_from_file_location("frozen_adic",adic_file)
        adic=importlib.util.module_from_spec(spec);spec.loader.exec_module(adic)
        controls=adic.control()
        (out/"controls.json").write_text(json.dumps(controls,indent=2)+"\n")
        prior=root/"cap-search/successor-20261205t2334z"
        repair=root/"cap-search/successor-20261206t0403z"
        partial=json.loads((prior/"replay-seed316208.selected.json").read_text())
        residual=json.loads((repair/"residual-support.json").read_text())
        prev_results=json.loads((repair/"results.json").read_text())
        assert len(prev_results)==3 and all(r["status"]=="EXHAUSTED" and not r["exact_upper_verified"] for r in prev_results)
        ids0=sorted(map(int,partial));assert len(ids0)==10
        assert residual["original_ids"]==ids0
        C,s,z,core=106,20,30,5
        comp,nc,starts,ends,outs,ins=native.phys.free_chains(C,s,z,core)
        tails,heads=sorted(outs),sorted(ins);n=len(tails)
        assert n==87 and nc==n+5
        oc={a:i for i,a in enumerate(tails)};ic={b:n+i for i,b in enumerate(heads)}
        variant=out/"row_dlx_cycle_mrv.cpp"
        shutil.copyfile(repair/"row_dlx_cycle_mrv.cpp",variant)
        subprocess.run(["g++","-O3","-std=c++17",str(variant),"-o",str(binary)],check=True,env=env,timeout=45)
        shutil.copyfile(__file__,out/"guarded-runner.py")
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
                    u,v=find(comp[a]),find(comp[b]);assert u!=v;parent[u]=v
                    flat.append((a,b))
            assert len({a for a,b in flat})==len(flat)==len({b for a,b in flat})
            return flat,{k:find(v) for k,v in comp.items()}
        allfixed=[]
        for rid in ids0:
            row=tuple(sorted(map(tuple,partial[str(rid)])))
            allfixed.append((sum(row[0]),row))
        full,_=replay(allfixed);assert len(full)==55
        # Exact bipartite degree support, not just per-slot nonemptiness.
        # A candidate edge belongs to a perfect matching iff, relative to
        # one perfect matching M, its tail -> M^{-1}(head) arc is on a
        # directed cycle (loops allowed). Symmetric difference of matchings
        # proves necessity; flipping an alternating cycle proves sufficiency.
        # This is a necessary degree condition only, not physical acyclicity
        # or a new unrestricted exclusion. Alternate it with the frozen pole
        # support filter, and then enumerate fresh rational neutral rows.
        def hall_support(edges,rt,rh):
            assert len(rt)==len(rh) and len(set(rt))==len(rt) and len(set(rh))==len(rh)
            adj={a:[] for a in rt}
            for a,b in edges:
                adj[a].append(b)
            match={}
            def augment(a,seen):
                for b in adj[a]:
                    if b in seen:continue
                    seen.add(b)
                    if b not in match or augment(match[b],seen):
                        match[b]=a
                        return True
                return False
            for a in rt:
                if not augment(a,set()):return [],False
            assert set(match)==set(rh) and set(match.values())==set(rt)
            reach={a:{a}|{match[b] for b in adj[a]} for a in rt}
            for k in rt:
                for a in rt:
                    if k in reach[a]:reach[a].update(reach[k])
            return [(a,b) for a,b in edges if a in reach[match[b]]],True
        # Independent enumeration of all perfect matchings in each tiny
        # graph tests the entire allowed-edge union, not just feasibility.
        import itertools,random
        control_count=0
        removed_control=0
        rng=random.Random(316208)
        for size,bits_list in [(3,range(1<<9)),(4,[rng.randrange(1<<16) for _ in range(256)])]:
            ts=list(range(size));hs=list(range(size,2*size))
            pairs=list(itertools.product(ts,hs))
            for bits in bits_list:
                es=[e for i,e in enumerate(pairs) if bits>>i&1]
                eset=set(es)
                matches=[set(zip(ts,p)) for p in itertools.permutations(hs) if set(zip(ts,p))<=eset]
                got,ok=hall_support(es,ts,hs)
                expected=set().union(*matches) if matches else set()
                assert ok==bool(matches) and set(got)==expected
                removed_control+=len(es)-len(got);control_count+=1
        (out/"hall-controls.json").write_text(json.dumps(dict(graphs=control_count,removed_edges=removed_control,method="all 3x3 graphs and 256 seeded 4x4 graphs; brute-force permutation union"),indent=2)+"\n")
        latest=root/"cap-search/successor-20261206t0850z"
        tested=json.loads((latest/"results.json").read_text())
        assert len(tested)==5 and all(not x["exact_upper_verified"] for x in tested)
        tried={x["mask"] for x in tested}
        assert tried=={1023,767,447,755,689}
        # Prior catalogue support is merely a heuristic for selecting new
        # frozen-row domains. Do not repeat the five just tried, and diversify
        # masks by Hamming distance. No other domains are excluded.
        pools=[]
        for lo,hi in ((32,50),(50,64),(64,74),(74,86)):
            pool=[x for x in residual["all_subsets"] if not x["zero_support_slots"] and lo<=x["fixed_slots"]<hi and x["mask"] not in tried]
            chosen=[]
            while pool and len(chosen)<12:
                x=max(pool,key=lambda r:(min((r["mask"]^m).bit_count() for m in tried|{y["mask"] for y in chosen}),r["min_support"],r["fixed_slots"],-r["mask"]))
                pool.remove(x);chosen.append(x)
            pools.append(chosen)
        order=[pool[i] for i in range(12) for pool in pools if i<len(pool)]
        assert len({x["mask"] for x in order})==len(order)
        class PoleBudget(Exception):pass
        def budget(signum,frame):raise PoleBudget()
        signal.signal(signal.SIGALRM,budget)
        scan=[];prepared={};scan_start=monotonic()
        for x in order:
            renew_if_due()
            if monotonic()-scan_start>100:break
            mask=x["mask"]
            fixed=[r for j,r in enumerate(allfixed) if mask>>j&1]
            flat,contracted=replay(fixed)
            rt=sorted(outs-{a for a,b in flat});rh=sorted(ins-{b for a,b in flat})
            arcs=[(a,b) for a in rt for b in rh if a!=b and contracted[a]!=contracted[b]]
            info=dict(mask=mask,fixed_ids=[rid for j,rid in enumerate(ids0) if mask>>j&1],fixed_slots=2*len(flat),raw_arcs=len(arcs),remaining_per_shore=len(rt),steps=[],status="UNPROCESSED")
            t0=monotonic()
            try:
                signal.alarm(8)
                rounds=0
                while True:
                    old=len(arcs)
                    arcs,k=native.phys.propagate(arcs);rounds+=k
                    before_hall=len(arcs)
                    arcs,ok=hall_support(arcs,rt,rh)
                    info["steps"].append(dict(before=old,after_poles=before_hall,after_hall=len(arcs),matching=ok))
                    if not ok:
                        info["status"]="NO_RESIDUAL_DEGREE_MATCHING"
                        break
                    if len(arcs)==before_hall:
                        info["status"]="HALL_SUPPORTED"
                        prepared[mask]=(arcs,rounds)
                        break
                info["supported_arcs"]=len(arcs)
            except PoleBudget:
                info["status"]="SUPPORT_BUDGET"
            finally:signal.alarm(0)
            info["seconds"]=monotonic()-t0
            scan.append(info)
        (out/"hall-scan.json").write_text(json.dumps(dict(prior_masks=sorted(tried),planned=[x["mask"] for x in order],scanned=scan),indent=2)+"\n")
        (out/"hall-supported-arcs.json").write_text(json.dumps({m:a for m,(a,k) in prepared.items()},separators=(",",":"))+"\n")
        # Prefer the most constrained still matching-supported residuals in
        # each size band. This ranking makes no feasibility assertion.
        masks=[]
        for lo,hi in ((32,50),(50,64),(64,74),(74,86)):
            possible=[x for x in scan if x["status"]=="HALL_SUPPORTED" and lo<=x["fixed_slots"]<hi]
            possible.sort(key=lambda x:(fractions.Fraction(x["supported_arcs"],x["remaining_per_shore"]),-x["fixed_slots"],x["mask"]))
            masks.extend(x["mask"] for x in possible[:3])
        assert not tried.intersection(masks)
        results=[];begin=monotonic()
        for mask in masks:
            renew_if_due()
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            assert head(BRANCH)==BASE
            if monotonic()-begin>620:break
            dest=out/f"residual-mask{mask}"
            fixed=[r for j,r in enumerate(allfixed) if mask>>j&1]
            flat,contracted=replay(fixed)
            rt=sorted(outs-{a for a,b in flat});rh=sorted(ins-{b for a,b in flat})
            raw=[(a,b) for a in rt for b in rh if a!=b and contracted[a]!=contracted[b]]
            info=dict(C=C,shift=s,sink=z,core_id=core,mask=mask,fixed_ids=[rid for j,rid in enumerate(ids0) if mask>>j&1],fixed_slots=2*len(flat),raw_arcs=len(raw),all_poles_complete=False,exact_upper_verified=False,cap_full_replay=False,formal_exclusion=False,full_problem_solved=False,source_sha256=sha(adic_file.read_bytes()),binary_sha256=sha(binary.read_bytes()))
            (dest.with_suffix(".fixed.json")).write_text(json.dumps(fixed)+"\n")
            t0=monotonic()
            arcs,rounds=prepared[mask]
            assert set(arcs)<=set(raw)
            independently_matched,ok=hall_support(arcs,rt,rh)
            assert ok and independently_matched==arcs
            info.update(supported_arcs=len(arcs),propagation_rounds=rounds,hall_support=True)
            (dest.with_suffix(".arcs.json")).write_text(json.dumps(arcs)+"\n")
            missing_t=sorted(set(rt)-{a for a,b in arcs});missing_h=sorted(set(rh)-{b for a,b in arcs})
            info.update(missing_tails=missing_t,missing_heads=missing_h)
            if missing_t or missing_h:
                info["status"]="RESIDUAL_SUPPORT_GAP"
                info["seconds"]=monotonic()-t0
                results.append(info);print("RESULT="+json.dumps(info),flush=True)
                continue
            by=collections.defaultdict(list)
            for a,b in arcs:by[a+b].append((a,b))
            # Preserve small baseline rows even at incomplete poles.
            base_rows=native.baseline.neutral_rows(arcs,contracted,C)+mixed_odd.odd_rows(arcs,contracted)
            rows={(S,tuple(sorted(r))) for S,r in base_rows}
            stats=[]
            for S,es in sorted(by.items()):
                renew_if_due()
                if monotonic()-begin>620:
                    stats.append(dict(S=S,status="GLOBAL_BUILD_BUDGET",enumeration_complete=False));break
                try:
                    signal.alarm(25)
                    found,complete,sizes,raw_count=adic.mitm(es,limit=200000,row_limit=50000)
                except PoleBudget:
                    stats.append(dict(S=S,status="POLE_BUDGET",enumeration_complete=False));continue
                finally:signal.alarm(0)
                added={(S,r) for r in found if compatible_with_chains(r,contracted)}
                rows.update(added)
                stats.append(dict(S=S,arcs=len(es),half_sizes=sizes,enumeration_complete=complete,neutral_subsets=raw_count,retained=len(added)))
            info["all_poles_complete"]=len(stats)==len(by) and all(s["enumeration_complete"] for s in stats)
            info["pole_stats"]=stats
            rows=sorted(rows,key=lambda x:(len(x[1]),x[0],x[1]))
            allowed=set(arcs)
            for S,row in rows:
                assert row and all(a+b==S and (a,b) in allowed for a,b in row)
                assert len({a for a,b in row})==len(row)==len({b for a,b in row})
                assert sum(fractions.Fraction(1,b-a) for a,b in row)==0 and compatible_with_chains(row,contracted)
            catalogue=fixed+rows
            info["residual_rows"]=len(rows)
            info["rows_by_arity"]=dict(collections.Counter(len(r) for S,r in rows))
            (dest.with_suffix(".rows.json")).write_text(json.dumps(catalogue,separators=(",",":"))+"\n")
            packet=dest.with_suffix(".dlx")
            with packet.open("w") as f:
                print(2*n,nc,len(catalogue),file=f)
                for S,row in catalogue:
                    print(2*len(row),len(row),*[oc[a] for a,b in row],*[ic[b] for a,b in row],*[c for a,b in row for c in (comp[a],comp[b])],file=f)
            info["packet_sha256"]=sha(packet.read_bytes())
            info["row_catalog_sha256"]=sha(dest.with_suffix(".rows.json").read_bytes())
            renew_if_due()
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            seed=316220+len(results)
            with dest.with_suffix(".stdout").open("w") as so,dest.with_suffix(".stderr").open("w") as se:
                try:
                    p=subprocess.run([str(binary),str(packet),"30","0",str(seed)],env=env,stdout=so,stderr=se,timeout=45)
                    info["exit_code"]=p.returncode
                except subprocess.TimeoutExpired:
                    info["exit_code"]=None
            if info["exit_code"]==0:
                r=json.loads(dest.with_suffix(".stdout").read_text())
                assert r["status"] in ("FOUND","BUDGET","EXHAUSTED")
                info.update(status=r["status"],search=r)
                ids=r["row_ids"] if r["status"]=="FOUND" else r["best_ids"]
                assert len(ids)==len(set(ids)) and all(type(i) is int and 0<=i<len(catalogue) for i in ids)
                selected,unused=replay([catalogue[i] for i in ids])
                assert 2*len(selected)==r["best_covered"]
                info["independently_replayed_slots"]=2*len(selected)
                (dest.with_suffix(".selected.json")).write_text(json.dumps({i:catalogue[i] for i in ids})+"\n")
                if r["status"]=="FOUND":
                    assert set(range(len(fixed)))<=set(ids) and len(selected)==n
                    native.phys.save_incumbent(info,dest,selected)
            else:info["status"]="INTERRUPTED_OR_ERROR_NO_RECEIPT"
            info["seconds"]=monotonic()-t0
            results.append(info)
            (dest.with_suffix(".receipt.json")).write_text(json.dumps(info,indent=2)+"\n")
            print("RESULT="+json.dumps(info),flush=True)
            if info["cap_full_replay"]:
                q=subprocess.run([sys.executable,str(root/"cap-prefix-review/export_mixed_q.py"),str(dest.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],cwd=root,env=env,capture_output=True,text=True,timeout=50)
                (out/"export.stdout").write_text(q.stdout);(out/"export.stderr").write_text(q.stderr)
                info["export_exit"]=q.returncode
                break
            if info["exact_upper_verified"]:break
        (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
        state["latest_hall_residual_results"]="cap-search/successor-20261206t1225z/results.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]="Review Hall-supported residual domains and exact row receipts. If no full cap, target a different frozen-row domain or core/width with exact pole equations. Full 48 paths, Q orbits and official checker remain required."
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# C106 Hall-supported residual construction\n\nPinned input "+BASE+". Fresh frozen-row domains; alternate exact pole support with matching-supported arc filtering. For a perfect matching M, an edge is usable in some matching exactly when its tail to inverse-matched head arc lies on a directed cycle, by alternating cycles and symmetric differences. Brute-force tiny matching unions check the implementation. Enumerate fresh exact rational neutral rows only in the matched residual domains. No solver status is a formal exclusion.\n\nScanned "+str(len(scan))+" domains, "+str(len(prepared))+" matching-supported; see hall-scan.json and hall-controls.json.\n\n"+json.dumps({"masks":masks,"results":[{k:v for k,v in r.items() if k!="pole_stats"} for r in results]},indent=2)+"\n\nNext: "+state["next"]+"\n"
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
        git(research,"commit","-q","-m","Filter fresh C106 residual domains by exact Hall and pole support")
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
