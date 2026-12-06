"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="bb2f0ffe35d695f9e02b071f391cecbeecb20bfe"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
OLD_CHECKPOINT={"commit":BASE,"path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t2334z/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261206t0403z-residual-repair"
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
        out=root/"cap-search"/"successor-20261206t0403z"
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
        # Reuse the immutable million-row catalogue; never rerun pole enumeration.
        frozen=root/"cap-search/successor-20261205t1806z"
        packed=json.loads((frozen/"PACKED.json").read_text())
        import gzip
        def unpack(entry,dest):
            meta=packed[str(entry.relative_to(research))]
            z=b"".join((research/p).read_bytes() for p in meta["parts"])
            assert sha(z)==meta["gzip_sha256"]
            import io
            h=hashlib.sha256(); size=0
            with gzip.GzipFile(fileobj=io.BytesIO(z)) as f,dest.open("wb") as g:
                for chunk in iter(lambda:f.read(1024*1024),b""):
                    h.update(chunk);size+=len(chunk);g.write(chunk)
            assert h.hexdigest()==meta["sha256"] and size==meta["bytes"]
        stem=frozen/"C106-core5-s20-z30"
        info=json.loads(stem.with_suffix(".model.json").read_text())
        assert info["rows"]==1136550 and info["C"]==106 and info["core_id"]==5
        packet=tmp/"saved.dlx"
        unpack(stem.with_suffix(".dlx"),packet)
        assert packed[str(stem.with_suffix(".dlx").relative_to(research))]["sha256"]==info["packet_sha256"]
        # A new experiment, not another ordering of the unchanged global DLX:
        # determine which pieces of the archived 55-edge partial can coexist
        # with nonzero residual support, then force diverse retained subsets.
        # Each original row is indexed by the set of partial rows whose slots it
        # intersects. Subset zeta transform gives exact residual row counts.
        import numpy as np
        from array import array
        prior=root/"cap-search/successor-20261205t2334z"
        previous=json.loads((prior/"results.json").read_text())
        assert len(previous)==2 and all(r["status"]=="BUDGET" and r["search"]["best_covered"]==110 for r in previous)
        assert previous[0]["search"]["best_ids"]==previous[1]["search"]["best_ids"]
        ids0=sorted(previous[0]["search"]["best_ids"])
        partial=json.loads((prior/"replay-seed316208.selected.json").read_text())
        assert set(map(int,partial))==set(ids0) and len(ids0)==10
        n=len(info["tail_labels"]); ncols=2*n
        ti={v:i for i,v in enumerate(info["tail_labels"])}
        hi={v:i+n for i,v in enumerate(info["head_labels"])}
        owner=[0]*ncols; bitcols=[]; fixed_by_id={}
        for i,rid in enumerate(ids0):
            cols=[ti[a] for a,b in partial[str(rid)]]+[hi[b] for a,b in partial[str(rid)]]
            assert len(cols)==len(set(cols)) and not any(owner[c] for c in cols)
            for c in cols: owner[c]=1<<i
            bitcols.append(cols);fixed_by_id[rid]=cols
        assert sum(map(len,bitcols))==110
        nm=1<<len(ids0); full=nm-1
        hist=[[0]*ncols for _ in range(nm)]; masks=array("H"); mask_count=[0]*nm
        with packet.open() as f:
            ncol_file,ncomp,nrows=map(int,f.readline().split())
            assert ncol_file==ncols and nrows==info["rows"]
            for rid,line in enumerate(f):
                vals=list(map(int,line.split()));k=vals[0];cols=vals[2:2+k]
                assert len(cols)==k and len(set(cols))==k
                if rid in fixed_by_id: assert set(cols)==set(fixed_by_id[rid])
                m=0
                for c in cols:m|=owner[c]
                masks.append(m);mask_count[m]+=1
                row=hist[m]
                for c in cols:row[c]+=1
                if rid%200000==0:renew_if_due()
        assert len(masks)==nrows
        z=np.array(hist,dtype=np.int64)
        for bit in range(len(ids0)):
            step=1<<bit
            for j in range(0,nm,2*step):z[j+step:j+2*step]+=z[j:j+step]
        assert np.array_equal(z[-1],np.array(hist,dtype=np.int64).sum(axis=0))
        # Exact small direct control for the same transform, no solver inference.
        control=np.array([[1,0],[0,2],[3,0],[4,5]],dtype=np.int64)
        zz=control.copy()
        for bit in range(2):
            step=1<<bit
            for j in range(0,4,2*step):zz[j+step:j+2*step]+=zz[j:j+step]
        for m in range(4):
            assert np.array_equal(zz[m],control[[q for q in range(4) if q&m==q]].sum(axis=0))
        neighborhoods=[]
        for keep in range(1,nm):
            fixed=[c for i,cs in enumerate(bitcols) if keep&(1<<i) for c in cs]
            remaining=[c for c in range(ncols) if c not in set(fixed)]
            support=z[full^keep,remaining]
            dead=[c for c,v in zip(remaining,support) if not v]
            neighborhoods.append({"mask":keep,"fixed_ids":[rid for i,rid in enumerate(ids0) if keep&(1<<i)],"fixed_slots":len(fixed),"zero_support_slots":dead,"min_support":int(support.min()) if len(remaining) else 0,"rows_allowed":sum(mask_count[m] for m in range(nm) if not m&keep)+keep.bit_count()})
        viable=[a for a in neighborhoods if not a["zero_support_slots"]]
        viable.sort(key=lambda a:(-a["fixed_slots"],-a["min_support"],a["mask"]))
        chosen_nb=[]
        for a in viable:
            if all((a["mask"]^b["mask"]).bit_count()>=2 for b in chosen_nb):
                chosen_nb.append(a)
            if len(chosen_nb)==3:break
        (out/"residual-support.json").write_text(json.dumps({"original_ids":ids0,"ncols":ncols,"full_partial":neighborhoods[-1],"viable_count":len(viable),"selected":chosen_nb,"all_subsets":neighborhoods},indent=2)+"\n")
        print("REPAIR_NEIGHBORHOODS="+json.dumps({"viable":len(viable),"full_partial":neighborhoods[-1],"selected":chosen_nb}),flush=True)
        def restricted_packet(nb):
            fixed=set(nb["fixed_ids"]);keep=nb["mask"]; mapping=[]
            target=tmp/"repair.dlx"
            with packet.open() as f,target.open("w") as g:
                f.readline();g.write(f"{ncols} {ncomp} {nb['rows_allowed']}\n")
                for rid,line in enumerate(f):
                    if not masks[rid]&keep or rid in fixed:
                        mapping.append(rid);g.write(line)
            assert len(mapping)==nb["rows_allowed"] and fixed.issubset(mapping)
            assert all((masks[i]&keep)==0 or i in fixed for i in mapping)
            h=hashlib.sha256()
            with target.open("rb") as f:
                for chunk in iter(lambda:f.read(1024*1024),b""):h.update(chunk)
            return target,mapping,h.hexdigest()
        # Two materially different row ordering rules plus exact cycle-aware
        # column selection. The row indices remain the original catalogue IDs.
        original=root/"cap-search/row-dlx/row_dlx.cpp"
        cpp=original.read_text()
        def change(a,b):
            global cpp
            assert cpp.count(a)==1, a
            cpp=cpp.replace(a,b)
        change("size_t max_depth=0;","size_t max_depth=0, best_covered=0;\n    std::vector<int> best_ids;")
        change("if (!a[0].r) {found=true; return;}","""size_t covered=0;
        for(int id:chosen) covered+=rows[id].columns.size();
        if(covered>best_covered){best_covered=covered;best_ids=chosen;}
        if (!a[0].r) {found=true; return;}""")
        change("if (!count[c]) return;\n        cover(c);","""if (!count[c]) return;
        // Cycle-invalid rows cannot belong to any descendant of this state.
        // Inspect a bounded number of low-support columns to strengthen MRV.
        if(count[c]<=64) {
            auto valid_count=[&](int col){
                int n=0;
                for(int i=a[col].d;i!=col;i=a[i].d){
                    size_t cp=forest.checkpoint(); bool ok=true;
                    for(auto [u,v]:rows[a[i].row].edges)
                        if(!forest.join(u,v)){ok=false;break;}
                    forest.rollback(cp);
                    n+=ok;
                }
                return n;
            };
            int best=valid_count(c), inspected=0;
            if(!best)return;
            for(int j=a[0].r;j && inspected<12;j=a[j].r){
                if(j==c || count[j]>64)continue;
                ++inspected;int n=valid_count(j);
                if(!n)return;
                if(n<best){c=j;best=n;}
            }
        }
        cover(c);""")
        change("for(int id:order) {","""std::vector<int> freq(ncols);
        for(const auto& row:rows)for(int col:row.columns)++freq[col];
        std::vector<double> score(rows.size());
        for(size_t i=0;i<rows.size();++i){
            for(int c:rows[i].columns)score[i]+=1.0/std::sqrt(freq[c]);
            if(seed%2==0)score[i]=rows[i].columns.size();
        }
        std::stable_sort(order.begin(),order.end(),[&](int i,int j){return score[i]>score[j];});
        for(int id:order) {""")
        change('std::cout<<"]}\\n";','''std::cout<<"],\\\"best_covered\\\":"<<best_covered<<",\\\"best_ids\\\":[";
        for(size_t k=0;k<best_ids.size();++k){if(k)std::cout<<',';std::cout<<best_ids[k];}
        std::cout<<"]}\\n";''')
        variant=out/"row_dlx_cycle_mrv.cpp";variant.write_text(cpp)
        subprocess.run(["g++","-O3","-std=c++17",str(variant),"-o",str(binary)],check=True,env=env,timeout=45)
        # Small independent controls: a valid forest cover and a two-edge cycle.
        controls=[]
        for name,inp,want in [
            ("forest","4 3 2\n2 1 0 2 0 1\n2 1 1 3 1 2\n","FOUND"),
            ("cycle","4 2 2\n2 1 0 2 0 1\n2 1 1 3 1 0\n","EXHAUSTED"),
            ("uncovered","4 3 1\n2 1 0 2 0 1\n","EXHAUSTED")]:
            f=tmp/(name+".dlx");f.write_text(inp)
            for seed in (316208,316209):
                result=json.loads(subprocess.check_output([str(binary),str(f),"3","0",str(seed)],env=env))
                assert result["status"]==want
                controls.append({"name":name,"seed":seed,"result":result})
        (out/"controls.json").write_text(json.dumps(controls,indent=2)+"\n")
        shutil.copyfile(__file__,out/"guarded-runner.py")
        results=[]
        for idx,nb in enumerate(chosen_nb):
            renew_if_due()
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            assert head(BRANCH)==BASE
            seed=316210+idx
            restricted,mapping,restricted_hash=restricted_packet(nb)
            dest=out/f"repair-mask{nb['mask']}-seed{seed}"
            cmd=[str(binary),str(restricted),"85","0",str(seed)]
            started=monotonic()
            with dest.with_suffix(".stdout").open("w") as so,dest.with_suffix(".stderr").open("w") as se:
                proc=subprocess.Popen(cmd,cwd=root,env=env,stdout=so,stderr=se)
                try:
                    while proc.poll() is None:
                        try:proc.wait(timeout=12)
                        except subprocess.TimeoutExpired:
                            renew_if_due()
                            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
                            if monotonic()-started>240:
                                proc.kill();proc.wait();break
                finally:
                    if proc.poll() is None:proc.kill();proc.wait()
            row={"seed":seed,"exit_code":proc.returncode,"elapsed":monotonic()-started,"rows":info["rows"],"all_poles_complete":info["all_poles_complete"],"exact_upper_verified":False,"cap_full_replay":False,"formal_exclusion":False,"packet_sha256":info["packet_sha256"],"variant_sha256":sha(variant.read_bytes()),"binary_sha256":sha(binary.read_bytes())}
            row.update(neighborhood=nb,restricted_packet_sha256=restricted_hash,restricted_rows=len(mapping))
            if proc.returncode==0:
                result=json.loads(dest.with_suffix(".stdout").read_text());assert result["status"] in ("FOUND","EXHAUSTED","BUDGET")
                for k in ("row_ids","best_ids"):
                    assert all(type(i) is int and 0<=i<len(mapping) for i in result[k])
                    result[k]=[mapping[i] for i in result[k]]
                if result["status"]=="FOUND": assert set(nb["fixed_ids"]).issubset(result["row_ids"])
                row.update(status=result["status"],search=result)
                # Independently read selected physical rows even for best partials.
                ids=result["row_ids"] if result["status"]=="FOUND" else result["best_ids"]
                assert len(ids)==len(set(ids)) and all(type(i) is int and 0<=i<info["rows"] for i in ids)
                import collections, fractions
                wanted=set(ids); selected={}; n=len(info["tail_labels"])
                with packet.open() as f:
                    cols,components,nrows=map(int,f.readline().split());assert nrows==info["rows"] and cols==2*n
                    for i,line in enumerate(f):
                        if i not in wanted:continue
                        vals=list(map(int,line.split()));k,m=vals[:2]
                        assert k==2*m and len(vals)==2+k+2*m
                        tails=vals[2:2+m];heads=vals[2+m:2+k]
                        assert all(0<=v<n for v in tails) and all(n<=v<2*n for v in heads)
                        edges=[(info["tail_labels"][u],info["head_labels"][v-n]) for u,v in zip(tails,heads)]
                        assert len({u+v for u,v in edges})==1 and sum(fractions.Fraction(1,v-u) for u,v in edges)==0
                        expected=[c for u,v in zip(tails,heads) for c in (info["tail_components"][u],info["head_components"][v-n])]
                        assert vals[2+k:]==expected
                        selected[i]=edges
                assert set(selected)==wanted
                flat=[edge for i in ids for edge in selected[i]]
                assert len({a for a,b in flat})==len(flat)==len({b for a,b in flat})
                parent=list(range(info["chain_components"]))
                def find(u):
                    while parent[u]!=u:u=parent[u]
                    return u
                tails=dict(zip(info["tail_labels"],info["tail_components"]));heads=dict(zip(info["head_labels"],info["head_components"]))
                for a,b in flat:
                    u,v=find(tails[a]),find(heads[b]);assert u!=v;parent[u]=v
                row["independently_replayed_slots"]=2*len(flat)
                assert 2*len(flat)==result["best_covered"]
                (dest.with_suffix(".selected.json")).write_text(json.dumps(selected,indent=2)+"\n")
                if result["status"]=="FOUND":
                    assert len(flat)==n
                    sys.path.insert(0,str(root/"cap-search/row-dlx"))
                    import run as native
                    # Reuse frozen physical reconstruction and independent 48-case verifier.
                    native.phys.save_incumbent(row,dest,flat)
            else:row.update(status="INTERRUPTED_OR_ERROR_NO_RECEIPT")
            results.append(row);print("RESULT="+json.dumps(row),flush=True)
            if row["cap_full_replay"]:
                q=subprocess.run([sys.executable,str(root/"cap-prefix-review/export_mixed_q.py"),str(dest.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],cwd=root,env=env,capture_output=True,text=True,timeout=50)
                (out/"export.stdout").write_text(q.stdout);(out/"export.stderr").write_text(q.stderr)
                row["export_exit"]=q.returncode
                break
            if row["exact_upper_verified"]:break
        (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
        state["latest_residual_repair_results"]="cap-search/successor-20261206t0403z/results.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]="Use residual-support masks and the exact independently replayed partials to target missing neutral rows at blocked slots, or switch to a distinct direct-pole domain. Do not repeat identical global replay or fixed-subset repair. No exclusion follows from truncated catalogue or search budgets. Full cap, all 48 paths, Q orbits and official checker remain required."
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# C106 core5 residual-support repair\n\nPinned input "+BASE+". The 10 neutral rows covering 110 slots were independently replayed in the previous checkpoint. Count every catalogue row by its exact conflict mask against those 10 rows, then use subset zeta sums to compute the available support at every uncovered slot for each retained subset. Zero support excludes only that specific fixed subset in this incomplete catalogue, not the full mathematical domain. For up to three diverse high-coverage feasible subsets, retain exactly the fixed rows and the rows disjoint from their slots; every fixed slot then has its unique row, so a full exact cover necessarily contains all retained rows. Original IDs are mapped back before independent exact rational and acyclicity checks.\n\n"+json.dumps({"viable":len(viable),"selected":chosen_nb,"full_partial":neighborhoods[-1],"results":results},indent=2)+"\n\nNext: "+state["next"]+"\n"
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
        git(research,"commit","-q","-m","Repair C106 partial using exact residual slot support")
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
