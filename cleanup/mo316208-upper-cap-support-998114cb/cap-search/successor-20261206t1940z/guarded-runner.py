"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="daa3e91189fad865c2fc410f681096cc4e79d5a7"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
OLD_CHECKPOINT={"commit":BASE,"path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261206t1535z/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261206t1940z-carry-serialization-repair"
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
        assert head(support_this.removeprefix("refs/heads/"))==os.environ["GITHUB_SHA"], "A different host source has been staged"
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
        if live(record,now) or record["expires_at"] is not None or record["generation"]!=13 or record["checkpoint"]!=OLD_CHECKPOINT:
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
    # The previous job built eight validated models, then failed before Solve.
    # Bind actual receipts and original binary models; this is the first solver
    # execution on these domains, not a repeat of an exhausted experiment.
    failed=root/"cap-search/successor-20261206t1535z"
    previous_results=json.loads((failed/"results.json").read_text())
    assert len(previous_results)==8
    prior_build_by_mask={}
    for r in previous_results:
        m=r["mask"]
        assert r["failure_stage"]=="build" and r["error"]=="TypeError: keys must be str, int, float, bool or None, not tuple"
        assert "status" not in r and not r["exact_upper_verified"] and not r["cap_full_replay"]
        assert json.loads((failed/f"carry-mask{m}.receipt.json").read_text())==r
        assert sha((failed/f"carry-mask{m}.pb").read_bytes())==r["model_sha256"]
        prior_build_by_mask[m]=r
    assert len(prior_build_by_mask)==8
    binary=tmp/"row_dlx"
    subprocess.run([sys.executable,"-c","import numpy, scipy; print(numpy.__version__,scipy.__version__)"],check=True,env=env)
    subprocess.run([sys.executable,"-m","pip","install","ortools==9.15.6755"],check=True,env=env,timeout=150)
    generation=None;checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261206t1940z"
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
        prior=root/"cap-search/successor-20261205t2334z"
        oldhall=root/"cap-search/successor-20261206t1225z"
        oldres=root/"cap-search/successor-20261206t0850z"
        partial=json.loads((prior/"replay-seed316208.selected.json").read_text())
        ids0=sorted(map(int,partial));assert len(ids0)==10
        allfixed=[(sum(partial[str(i)][0]),tuple(sorted(map(tuple,partial[str(i)])))) for i in ids0]
        C,s,z,core=106,20,30,5
        comp,nc,starts,ends,outs,ins=native.phys.free_chains(C,s,z,core)
        n=len(outs);assert n==87 and len(ins)==n and nc==n+5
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
        assert len(replay(allfixed)[0])==55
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
        scan=json.loads((oldhall/"hall-scan.json").read_text())["scanned"]
        tested={r["mask"] for r in json.loads((oldhall/"results.json").read_text())}
        tested|={r["mask"] for r in json.loads((oldres/"results.json").read_text())}
        assert len(tested)==17
        domains=json.loads((oldhall/"hall-supported-arcs.json").read_text())
        # Search *unattempted* Hall-supported masks, covering four density bands.
        # No reuse of the 12 exhausted DLX configurations.
        chosen=[]
        for lo,hi in ((32,50),(50,64),(64,74),(74,86)):
            candidates=[x for x in scan if x["status"]=="HALL_SUPPORTED" and lo<=x["fixed_slots"]<hi and x["mask"] not in tested]
            candidates.sort(key=lambda x:(fractions.Fraction(x["supported_arcs"],x["remaining_per_shore"]),-x["fixed_slots"],x["mask"]))
            chosen.extend(candidates[:2])
        assert len(chosen)==8 and len({x["mask"] for x in chosen})==len(chosen)
        assert chosen==json.loads((failed/"domains.json").read_text())["chosen"]
        assert {x["mask"] for x in chosen}==set(prior_build_by_mask)
        (out/"domains.json").write_text(json.dumps(dict(excluded_previously_tested=sorted(tested),chosen=chosen),indent=2)+"\n")
        results=[];begin=monotonic()
        for x in chosen:
            renew_if_due()
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            assert head(BRANCH)==BASE
            if monotonic()-begin>600:break
            mask=x["mask"];dest=out/f"carry-mask{mask}"
            info=dict(C=C,shift=s,sink=z,core_id=core,mask=mask,solver="CP-SAT exact signed base-16 carry / five-path circuit",base=base_digit,source_sha256=sha(pathlib.Path(__file__).read_bytes()),exact_upper_verified=False,cap_full_replay=False,full_problem_solved=False,formal_exclusion=False)
            t0=monotonic();stage="build"
            try:
                fixed=[r for j,r in enumerate(allfixed) if mask>>j&1]
                flat,contracted,roots=replay(fixed)
                rt=sorted(outs-{a for a,b in flat});rh=sorted(ins-{b for a,b in flat})
                assert len(rt)==len(rh)==x["remaining_per_shore"] and 2*len(flat)==x["fixed_slots"]
                arcs=sorted(map(tuple,domains[str(mask)]))
                assert len(arcs)==len(set(arcs))==x["supported_arcs"]
                assert all(a in rt and b in rh and a!=b and contracted[a]!=contracted[b] for a,b in arcs)
                model=cp.CpModel()
                vs=[model.new_bool_var(f"e{i}") for i in range(len(arcs))]
                outgoing=collections.defaultdict(list);incoming=collections.defaultdict(list);poles=collections.defaultdict(list)
                for i,(a,b) in enumerate(arcs):
                    outgoing[a].append(vs[i]);incoming[b].append(vs[i]);poles[a+b].append(i)
                for a in rt:model.add(sum(outgoing[a])==1)
                for b in rh:model.add(sum(incoming[b])==1)
                lookup={e:i for i,e in enumerate(arcs)}
                for i,(a,b) in enumerate(arcs):
                    if a<b and (b,a) in lookup:model.add(vs[i]+vs[lookup[b,a]]<=1)
                # Every pole has exact integer weights, regardless of LCM size.
                # Each row has coefficients in [-16,16]; no big-integer value
                # ever enters the solver's machine-integer coefficient fields.
                pole_desc=[];carry_count=0
                for S,ix in sorted(poles.items()):
                    L=math.lcm(*(abs(arcs[i][1]-arcs[i][0]) for i in ix))
                    w=[L//(arcs[i][1]-arcs[i][0]) for i in ix]
                    k=n_digits(w);ds=[digits(q,k) for q in w]
                    assert all(sum(v*base_digit**j for j,v in enumerate(d))==q for q,d in zip(w,ds))
                    # A tighter bound is the number of residual selected arcs;
                    # every digit prefix carry has absolute value <= that number.
                    carry=[0]+[model.new_int_var(-len(rt),len(rt),f"c{S}_{j}") for j in range(1,k)]+[0]
                    carry_count+=k-1
                    for j in range(k):
                        model.add(sum(ds[h][j]*vs[i] for h,i in enumerate(ix))+carry[j]==base_digit*carry[j+1])
                    pole_desc.append(dict(S=S,indices=ix,lcm=str(L),weights=list(map(str,w)),digits=k))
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
                assert {q for a,b,v in circuit for q in (a,b)}==set(range(len(unique)))
                model.add_circuit(circuit)
                assert not model.validate(),model.validate()
                pb=dest.with_suffix(".pb")
                assert model.export_to_file(str(pb))
                info.update(fixed_slots=2*len(flat),residual_arcs=len(arcs),residual_slots=2*len(rt),poles=len(pole_desc),carry_variables=carry_count,contracted_components=len(unique),model_sha256=sha(pb.read_bytes()),model_variables=len(model.proto.variables),model_constraints=len(model.proto.constraints))
                # The frozen run exported the binary model but JSON rejected its
                # tagged tuple keys. Keep typed labels as values, not keys.
                stage="serialize_model"
                old=prior_build_by_mask[mask]
                info.update(prior_build_checkpoint=BASE,prior_build_model_sha256=old["model_sha256"],
                            model_sha256_matches_previous=info["model_sha256"]==old["model_sha256"])
                assert info["model_sha256_matches_previous"], "reconstructed model differs from previously exported binary"
                assert all(type(k) in (int,tuple) and type(v) is int for k,v in contracted.items())
                component_records=[[list(k) if type(k) is tuple else k,v] for k,v in sorted(contracted.items(),key=lambda kv:(type(kv[0]).__name__,repr(kv[0])))]
                desc=dict(fixed=fixed,arcs=arcs,poles=pole_desc,residual_tails=rt,residual_heads=rh,components=component_records,starts=start,ends=end)
                model_text=json.dumps(desc,separators=(",",":"))+"\n"
                restored={tuple(k) if type(k) is list else k:v for k,v in json.loads(model_text)["components"]}
                assert restored==contracted and len(restored)==len(component_records), "component-label roundtrip failed"
                dest.with_suffix(".model.json").write_text(model_text)
                info["component_label_roundtrip"]=True
                info["model_description_sha256"]=sha(dest.with_suffix(".model.json").read_bytes())
                stage="solve"
                solver=cp.CpSolver()
                solver.parameters.max_time_in_seconds=65
                solver.parameters.num_search_workers=4
                solver.parameters.random_seed=316208+mask
                solver.parameters.stop_after_first_solution=True
                status=solver.solve(model)
                info.update(status=solver.status_name(status),solver_seconds=solver.wall_time,branches=solver.num_branches,conflicts=solver.num_conflicts,solver_response=solver.response_stats())
                assert status!=cp.MODEL_INVALID,solver.solution_info()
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
        (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
        state["latest_exact_carry_results"]="cap-search/successor-20261206t1940z/results.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]="Inspect actual solver receipts and raw selected edges. If a physical cap is verified, replay all 48 paths and Q orbits or obtain lower witnesses for its routing. If all eight models reached Solve without a candidate, do not repeat unchanged models; use a distinct construction. If a build or runtime failure prevented Solve, diagnose the exact stage before retrying. No canonical completion without official checking and matching upstream bytes."
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# Repaired exact signed-digit carry/circuit cap construction\n\nPinned input "+BASE+". Generation 13 validated and exported eight models but failed during tuple-key JSON serialization before any solver call. This successor writes component labels as typed JSON values, verifies lossless roundtrip and identical prior binary model SHA-256, and attempts the first actual solve on those eight domains. It avoids any finite neutral-row catalogue: every physical arc is a Boolean, each rational pole is an exact signed integer LCM equation split into base-16 digits, and a five-closure circuit excludes isolated cycles. Multiplying the digit equations by powers of 16 telescopes to the exact signed integer equality; integer carries bounded by the residual path-edge count suffice in the converse direction. All selected physical arcs are saved before independent Fraction and forest replay. A solver status alone is neither formal exclusion nor proof.\n\n"+json.dumps({"masks":[x["mask"] for x in chosen],"results":results},indent=2)+"\n\nNext: "+state["next"]+"\n"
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
        git(research,"commit","-q","-m","Search fresh C106 residual masks with exact signed carries")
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
