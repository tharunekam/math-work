"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="ef4d14018d99a95d253bc55eb28d74826a0ded61"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
OLD_CHECKPOINT={"commit":"ef4d14018d99a95d253bc55eb28d74826a0ded61","path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1419z/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261205t1806z-adic-width106"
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
        out=root/"cap-search"/"successor-20261205t1806z"
        out.mkdir(exist_ok=False)
        (out/"claim.json").write_text(json.dumps(claim,indent=2)+"\n")
        # Recover the observable result from the previous job log, not missing raw output.
        (out/"previous-log-recovery.json").write_text(json.dumps({"run":47538656212,"job":145731706310,"source_commit":"71aa08806aaa0fe399b4ab222757310217090bf5","claim_commit":"22c83c6865497a0fe9620dc078110f6e1cae7fc1","release_commit":"215e0e6f83265ecbcd1a9c17c77675f401faa447","configuration":[98,14,24,3],"exit_code":0,"elapsed":191.219421059,"status":"BUDGET","rows":632884,"base_rows":2745,"all_poles_complete":False,"exact_upper_verified":False,"cap_full_replay":False,"formal_exclusion":False,"rows_by_arity":{"3":612,"4":2133,"5":4279,"6":8780,"7":15770,"8":26043,"9":38987,"10":55518,"11":73105,"12":87995,"13":93947,"14":86721,"15":67032,"16":41968,"17":20415,"18":7391,"19":1870,"20":296,"21":22},"raw_catalogue_available":False,"failure":"Git push returned status 1 without printing stderr; no artifact and previous checkpoint retained. Cause unconfirmed."},indent=2)+"\n")
        (out/"frozen-inputs.json").write_text(json.dumps(deps,indent=2)+"\n")
        original=root/"cap-search/row-dlx/primitive_pole_mitm.py";assert original.is_file() and sha(original.read_bytes())==deps[str(original.relative_to(research))]
        job=original.with_name("primitive_pole_mitm_adic.py")
        assert not job.exists()
        job.write_text("\"\"\"Exact whole-pole enumeration and primitive neutral-row reduction.\nEvery neutral arc set partitions into inclusion-minimal neutral subsets. Splitting a compatible row preserves slot disjointness and acyclicity. No negative theorem is claimed for a truncated or budget-limited search.\"\"\"\nimport argparse, collections, fractions, itertools, json, math, pathlib, subprocess, time\nimport run as native\nimport mixed_odd\nphys=native.phys\nfrom tile_cap_search import compatible_with_chains\ndef choices(groups):\n    if not groups:\n        yield 0,0\n        return\n    for w,e in groups[0]:\n        for t,es in choices(groups[1:]):\n            yield w+t, e|es\n\ndef masks_to_rows(masks,es):\n    for m in masks:\n        yield tuple(e for i,e in enumerate(es) if m>>i&1)\n\ndef primitive_masks(masks,n):\n    # An accepted mask is inclusion-minimal. For any new mask, intersect\n    # the primitive index with complements of missing-edge incidence sets.\n    incidence=[0]*n\n    live=0\n    kept=[]\n    full=(1<<n)-1\n    for m in sorted(set(masks),key=lambda x:(x.bit_count(),x)):\n        candidate=live\n        missing=full^m\n        while missing and candidate:\n            b=missing&-missing\n            candidate &= ~incidence[b.bit_length()-1]\n            missing ^= b\n        if candidate:\n            continue\n        idx=1<<len(kept)\n        kept.append(m)\n        live|=idx\n        for i in range(n):\n            if m>>i&1:incidence[i]|=idx\n    return kept\n\ndef prune_unique_max(es):\n    # At most one signed arc of each absolute difference is legal at a pole.\n    # A unique largest positive p-adic denominator valuation cannot occur in\n    # any zero sum: multiply by the common denominator and reduce modulo p.\n    ds={abs(b-a) for a,b in es}\n    vals={}\n    for d in ds:\n        x=d;p=2;v={}\n        while p*p<=x:\n            while x%p==0:\n                v[p]=v.get(p,0)+1;x//=p\n            p+=1\n        if x>1:v[x]=v.get(x,0)+1\n        vals[d]=v\n    while ds:\n        drop=set()\n        for p in {p for d in ds for p in vals[d]}:\n            m=max(vals[d].get(p,0) for d in ds)\n            top=[d for d in ds if vals[d].get(p,0)==m]\n            if m>0 and len(top)==1:drop.add(top[0])\n        if not drop:break\n        ds-=drop\n    return [e for e in es if abs(e[1]-e[0]) in ds]\n\ndef check_decompositions(masks,minimal,n):\n    # Exact incidence-indexed subset lookup, instead of scanning all retained\n    # primitive masks for every raw mask. Remainders must be enumerated masks.\n    index=[0]*n\n    minimal_set=set(minimal)\n    full=(1<<n)-1\n    for i,q in enumerate(minimal):\n        left=q\n        while left:\n            b=left&-left\n            index[b.bit_length()-1]|=1<<i\n            left^=b\n    allrows=(1<<len(minimal))-1\n    for m in masks:\n        left=m\n        while left and left not in minimal_set:\n            cand=allrows\n            missing=full^left\n            while missing and cand:\n                b=missing&-missing\n                cand &= ~index[b.bit_length()-1]\n                missing^=b\n            assert cand\n            q=minimal[(cand&-cand).bit_length()-1]\n            assert q and (q&left)==q\n            left^=q\n            assert not left or left in masks\n\ndef mitm(es,limit=150000,row_limit=250000):\n    es=sorted(set(prune_unique_max(es)))\n    if not es:return [],True,[1,1],0\n    L=math.lcm(*(abs(b-a) for a,b in es))\n    g=collections.defaultdict(list)\n    for i,(a,b) in enumerate(es):g[abs(b-a)].append((L//(b-a),1<<i))\n    groups=[[(0,0)]+sorted(g[k]) for k in sorted(g)]\n    halves=[[],[]]; sizes=[1,1]\n    for group in sorted(groups,key=len,reverse=True):\n        i=min(range(2),key=lambda j:sizes[j]);halves[i].append(group);sizes[i]*=len(group)\n    if max(sizes)>limit:return [],False,sizes,0\n    lookup=collections.defaultdict(list)\n    for w,e in choices(halves[0]):lookup[w].append(e)\n    masks=set()\n    complete=True\n    for w,e in choices(halves[1]):\n        for f in lookup.get(-w,()):\n            if e|f:masks.add(e|f)\n            if len(masks)>=row_limit:complete=False;break\n        if not complete:break\n    raw_count=len(masks)\n    if complete:\n        minimal=primitive_masks(masks,len(es))\n        # Independent decomposition check: every enumerated neutral row is a\n        # disjoint union of retained neutral rows. At complete poles the\n        # greedy remainder remains a member of the exact neutral universe.\n        check_decompositions(masks,minimal,len(es))\n        masks=minimal\n    return list(masks_to_rows(masks,es)),complete,sizes,raw_count\ndef control():\n    # Independent signed rational Cartesian product on small one-/two-direction domains.\n    for S in (30,31):\n        es=[((S-d)//2,(S+d)//2) for d in range(1,14) if (S-d)%2==0]\n        for rev in (False,True):\n            arcs=es+[e[::-1] for e in es if rev or e[0]%3==0]\n            g=collections.defaultdict(list)\n            for a,b in arcs:g[abs(b-a)].append((a,b))\n            want=set()\n            for rr in itertools.product(*[[None]+v for v in g.values()]):\n                row=tuple(sorted(e for e in rr if e is not None))\n                if row and sum(fractions.Fraction(1,b-a) for a,b in row)==0:want.add(row)\n            got,complete,_,count=mitm(arcs)\n            minimal={r for r in want if not any(set(q)<set(r) for q in want)}\n            assert complete and count==len(want) and set(got)==minimal and len(got)==len(minimal)\n    # Independent exact rational validation of iterative pruning across\n    # randomly generated signed denominator domains.\n    import random\n    rng=random.Random(316208)\n    count=0;removed=0\n    for _ in range(400):\n        ds=rng.sample(range(1,32),rng.randrange(1,9))\n        es=[(0,s*d) for d in ds for s in (-1,1) if rng.randrange(3)]\n        g=collections.defaultdict(list)\n        for a,b in es:g[abs(b-a)].append((a,b))\n        kept=set(prune_unique_max(es));removed+=len(es)-len(kept)\n        for rr in itertools.product(*[[None]+v for v in g.values()]):\n            row=[e for e in rr if e is not None]\n            if sum((fractions.Fraction(1,b-a) for a,b in row),fractions.Fraction())==0:\n                assert set(row)<=kept\n            count+=1\n    assert (count,removed)==(67697,2199)\n    return dict(small_pole_controls=4,random_domains=400,rational_assignments=count,removed_arcs=removed,seed=316208)\ndef run(args):\n    start=time.monotonic();out=args.out;out.parent.mkdir(parents=True,exist_ok=True)\n    info=dict(C=args.C,shift=args.s,sink=args.z,core_id=args.core,solver=\"complete-pole primitive integer MITM / rollback DLX\",scope=\"inclusion-minimal neutral subsets at complete poles; truncated poles retain every enumerated compatible row and the baseline\",formal_exclusion=False,full_problem_solved=False,exact_upper_verified=False,cap_full_replay=False,solver_incumbent=False,control=control(),source_sha256=phys.digest(__file__))\n    comp,nc,starts,ends,outs,ins=phys.free_chains(args.C,args.s,args.z,args.core)\n    tails,heads=sorted(outs),sorted(ins);n=len(tails);assert nc==n+5\n    raw=[(a,b) for a in tails for b in heads if a!=b and comp[a]!=comp[b]]\n    arcs,rounds=phys.propagate(raw)\n    by=collections.defaultdict(list)\n    for a,b in arcs:by[a+b].append((a,b))\n    baseline=native.baseline.neutral_rows(arcs,comp,args.C)+mixed_odd.odd_rows(arcs,comp)\n    rows={(S,tuple(sorted(r))) for S,r in baseline};base_count=len(rows);stats=[]\n    for S,es in sorted(by.items()):\n        found,complete,sizes,raw_count=mitm(sorted(es))\n        accepted=set()\n        for r in found:\n            if compatible_with_chains(r,comp):accepted.add((S,r))\n        prior={r for r in rows if r[0]==S}\n        if complete:\n            # Check every prior compatible row independently decomposes into\n            # retained compatible primitives. A subset of a forest is a forest.\n            for _,r in prior:\n                remaining=set(r)\n                while remaining:\n                    q=next((q for _,q in accepted if set(q)<=remaining),None)\n                    assert q\n                    remaining.difference_update(q)\n            rows.difference_update(prior)\n        rows.update(accepted)\n        stats.append(dict(S=S,arcs=len(es),pruned_arcs=len(es)-len(prune_unique_max(es)),half_sizes=sizes,enumeration_complete=complete,neutral_subsets=raw_count,retained_before_compatibility=len(found),compatible_rows=len(accepted),prior_rows=len(prior)))\n        with out.with_suffix(\".pole-progress.jsonl\").open(\"a\") as pf:\n            pf.write(json.dumps(stats[-1])+\"\\n\")\n    rows=sorted(rows,key=lambda x:(len(x[1]),x[0],x[1]))\n    for S,r in rows:\n        assert all(a+b==S for a,b in r) and len({abs(b-a) for a,b in r})==len(r)\n        assert len({a for a,b in r})==len(r)==len({b for a,b in r})\n        assert sum(fractions.Fraction(1,b-a) for a,b in r)==0\n        assert compatible_with_chains(r,comp)\n    oc={a:i for i,a in enumerate(tails)};ic={b:n+i for i,b in enumerate(heads)}\n    packet=out.with_suffix(\".dlx\")\n    with packet.open(\"w\") as f:\n        print(2*n,nc,len(rows),file=f)\n        for S,r in rows:print(2*len(r),len(r),*[oc[a] for a,b in r],*[ic[b] for a,b in r],*[c for a,b in r for c in (comp[a],comp[b])],file=f)\n    cat=out.with_suffix(\".rows.json\");phys.write_json(cat,rows)\n    info.update(raw_arcs=len(raw),supported_arcs=len(arcs),propagation_rounds=rounds,base_rows=base_count,rows=len(rows),rows_by_arity=dict(collections.Counter(len(r) for S,r in rows)),all_poles_complete=all(s[\"enumeration_complete\"] for s in stats),pole_stats=stats,free_slots=n,columns=2*n,chain_components=nc,tail_labels=tails,head_labels=heads,tail_components=[comp[a] for a in tails],head_components=[comp[b] for b in heads],packet_sha256=phys.digest(packet),row_catalog_sha256=phys.digest(cat),build_seconds=time.monotonic()-start,binary_sha256=phys.digest(args.binary))\n    phys.write_json(out.with_suffix(\".model.json\"),info)\n    proc=subprocess.run([str(args.binary.resolve()),str(packet),\"100\",\"0\",\"0\"],capture_output=True,text=True,check=True,timeout=115)\n    result=json.loads(proc.stdout);assert result[\"status\"] in (\"FOUND\",\"BUDGET\",\"EXHAUSTED\")\n    info.update(status=result[\"status\"],search=result,solver_incumbent=result[\"status\"]==\"FOUND\")\n    if info[\"solver_incumbent\"]:\n        ids=result[\"row_ids\"];assert len(set(ids))==len(ids) and all(0<=i<len(rows) for i in ids)\n        selected=[e for i in ids for e in rows[i][1]]\n        assert collections.Counter(a for a,b in selected)==collections.Counter(tails)\n        assert collections.Counter(b for a,b in selected)==collections.Counter(heads)\n        phys.save_incumbent(info,out,selected)\n    info[\"total_seconds\"]=time.monotonic()-start\n    phys.write_json(out.with_suffix(\".receipt.json\"),info)\n    print(json.dumps({k:info[k] for k in (\"status\",\"rows\",\"base_rows\",\"all_poles_complete\",\"rows_by_arity\",\"search\",\"exact_upper_verified\",\"cap_full_replay\")}),flush=True)\nif __name__==\"__main__\":\n    p=argparse.ArgumentParser()\n    for k in (\"C\",\"s\",\"z\",\"core\"):p.add_argument(k,type=int)\n    p.add_argument(\"--out\",type=pathlib.Path,required=True);p.add_argument(\"--binary\",type=pathlib.Path,required=True)\n    run(p.parse_args())\n")
        compile(job.read_text(),str(job),"exec")
        shutil.copyfile(job,out/"primitive_pole_mitm_adic.py")
        shutil.copyfile(__file__,out/"guarded-runner.py")
        results=[]
        for C,s,z,core in [(106,20,30,5)]:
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
                            if monotonic()-started>420:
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
        state["latest_pole_mitm_results"]="cap-search/successor-20261205t1806z/results.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]="C106 core5 was previously interrupted before producing a receipt. This distinct configuration uses the p-adic pruning and longer budget, with deterministic lossless packing for oversized files and explicit git failure diagnostics. C98 core3 returned BUDGET with 632884 rows in the previous log; do not repeat it. Check actual completeness and any witness; no unrestricted impossibility follows from incomplete enumeration. If a cap is found, independently replay all 48 paths and the exact official checker."
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report=" # P-adic pruned primitive neutral-row candidate search\n\nFrozen scoped checkpoint "+BASE+"; parent "+PARENT+". Every neutral row partitions into inclusion-minimal neutral rows: if it is not minimal, remove a nonempty proper neutral subset, and the remainder is neutral; induction on cardinality gives the partition. Subsets preserve the original slot disjointness and forest property, so a complete primitive catalogue suffices for physical cap construction. Iterative unique-maximal p-adic pruning deletes only denominators excluded from every legal zero sum; multiplying by the common denominator and reducing modulo the prime proves the exclusion. The independent exact controls compare 67697 rational assignments in 400 synthetic domains, and the incidence-indexed subset lookup checks each decomposition. The expanded exact integer MITM enumerates both directions; on complete poles it retains only inclusion-minimal rows and checks exact decomposition of every raw neutral mask and of prior compatible rows. On truncated poles it retains all discovered compatible rows and the old library. Rational checks validate every retained row, and four independent rational Cartesian-product controls compare the primitive sets. The existing rollback DLX chooses the least-supported remaining slot and checks physical acyclicity. No formal exclusion follows from any solver status in this packet. Exact candidate and 48-case replay, if present, are retained; no canonical proof/checker acceptance or publication is asserted.\n\nResults: \n\n"+json.dumps(results,indent=2)+"\n\nNext: "+state["next"]+"\n"
        (out/"REPORT.md").write_text(report)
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
        git(research,"commit","-q","-m","P-adic pruned C98 core3 search and exact pole progress")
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
