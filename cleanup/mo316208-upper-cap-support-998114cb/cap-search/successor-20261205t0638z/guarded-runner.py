"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="213400c2056fabe2ff3420fd40be131930b3365d"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
OLD_CHECKPOINT={"commit":"213400c2056fabe2ff3420fd40be131930b3365d","path":"cleanup/mo316208-upper-cap-support-998114cb/verification-cap67/checked-run-47445299106/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261205t0638z-pole-mitm"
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


import shutil
from time import monotonic
JOB_SOURCE="\"\"\"Exact integer whole-pole meet-in-the-middle candidate catalogue.\nTruncated poles retain all compatible 3/4 rows; no negative theorem is claimed.\"\"\"\nimport argparse, collections, fractions, itertools, json, math, pathlib, subprocess, time\nimport run as native\nimport mixed_odd\nphys=native.phys\nfrom tile_cap_search import compatible_with_chains\ndef choices(groups):\n    if not groups:\n        yield 0,()\n        return\n    for w,e in groups[0]:\n        for t,es in choices(groups[1:]):\n            yield w+t, es+(() if e is None else (e,))\ndef mitm(es,limit=120000,row_limit=4000):\n    L=math.lcm(*(abs(b-a) for a,b in es))\n    g=collections.defaultdict(list)\n    for a,b in es:g[abs(b-a)].append((L//(b-a),(a,b)))\n    groups=[[(0,None)]+sorted(g[k]) for k in sorted(g)]\n    halves=[[],[]]; sizes=[1,1]\n    for group in sorted(groups,key=len,reverse=True):\n        i=min(range(2),key=lambda j:sizes[j]);halves[i].append(group);sizes[i]*=len(group)\n    if max(sizes)>limit:return [],False,sizes\n    lookup=collections.defaultdict(list)\n    for w,e in choices(halves[0]):lookup[w].append(e)\n    rows=[]\n    for w,e in choices(halves[1]):\n        for f in lookup.get(-w,()):\n            if e or f:\n                rows.append(tuple(sorted(e+f)))\n                if len(rows)>=row_limit:return rows,False,sizes\n    return rows,True,sizes\ndef control():\n    # Independent signed rational Cartesian product on small one-/two-direction domains.\n    for S in (30,31):\n        es=[((S-d)//2,(S+d)//2) for d in range(1,14) if (S-d)%2==0]\n        for rev in (False,True):\n            arcs=es+[e[::-1] for e in es if rev or e[0]%3==0]\n            g=collections.defaultdict(list)\n            for a,b in arcs:g[abs(b-a)].append((a,b))\n            want=set()\n            for rr in itertools.product(*[[None]+v for v in g.values()]):\n                row=tuple(sorted(e for e in rr if e is not None))\n                if row and sum(fractions.Fraction(1,b-a) for a,b in row)==0:want.add(row)\n            got,complete,_=mitm(arcs)\n            assert complete and set(got)==want and len(got)==len(want)\n    return \"four exact rational Cartesian-product controls passed\"\ndef run(args):\n    start=time.monotonic();out=args.out;out.parent.mkdir(parents=True,exist_ok=True)\n    info=dict(C=args.C,shift=args.s,sink=args.z,core_id=args.core,solver=\"whole-pole integer MITM / rollback DLX\",scope=\"whole neutral subsets at complete poles; truncated poles use discovered rows and all compatible triples/quartets\",formal_exclusion=False,full_problem_solved=False,exact_upper_verified=False,cap_full_replay=False,solver_incumbent=False,control=control(),source_sha256=phys.digest(__file__))\n    comp,nc,starts,ends,outs,ins=phys.free_chains(args.C,args.s,args.z,args.core)\n    tails,heads=sorted(outs),sorted(ins);n=len(tails);assert nc==n+5\n    raw=[(a,b) for a in tails for b in heads if a!=b and comp[a]!=comp[b]]\n    arcs,rounds=phys.propagate(raw)\n    by=collections.defaultdict(list)\n    for a,b in arcs:by[a+b].append((a,b))\n    baseline=native.baseline.neutral_rows(arcs,comp,args.C)+mixed_odd.odd_rows(arcs,comp)\n    rows={(S,tuple(sorted(r))) for S,r in baseline};base_count=len(rows);stats=[]\n    for S,es in sorted(by.items()):\n        found,complete,sizes=mitm(sorted(es))\n        accepted=set()\n        for r in found:\n            if compatible_with_chains(r,comp):accepted.add((S,r))\n        prior={r for r in rows if r[0]==S}\n        if complete:assert prior<=accepted\n        rows.update(accepted)\n        stats.append(dict(S=S,arcs=len(es),half_sizes=sizes,enumeration_complete=complete,neutral_subsets=len(found),compatible_rows=len(accepted),prior_rows=len(prior)))\n    rows=sorted(rows,key=lambda x:(len(x[1]),x[0],x[1]))\n    for S,r in rows:\n        assert all(a+b==S for a,b in r) and len({abs(b-a) for a,b in r})==len(r)\n        assert len({a for a,b in r})==len(r)==len({b for a,b in r})\n        assert sum(fractions.Fraction(1,b-a) for a,b in r)==0\n        assert compatible_with_chains(r,comp)\n    oc={a:i for i,a in enumerate(tails)};ic={b:n+i for i,b in enumerate(heads)}\n    packet=out.with_suffix(\".dlx\")\n    with packet.open(\"w\") as f:\n        print(2*n,nc,len(rows),file=f)\n        for S,r in rows:print(2*len(r),len(r),*[oc[a] for a,b in r],*[ic[b] for a,b in r],*[c for a,b in r for c in (comp[a],comp[b])],file=f)\n    cat=out.with_suffix(\".rows.json\");phys.write_json(cat,rows)\n    info.update(raw_arcs=len(raw),supported_arcs=len(arcs),propagation_rounds=rounds,base_rows=base_count,rows=len(rows),rows_by_arity=dict(collections.Counter(len(r) for S,r in rows)),all_poles_complete=all(s[\"enumeration_complete\"] for s in stats),pole_stats=stats,free_slots=n,columns=2*n,chain_components=nc,tail_labels=tails,head_labels=heads,tail_components=[comp[a] for a in tails],head_components=[comp[b] for b in heads],packet_sha256=phys.digest(packet),row_catalog_sha256=phys.digest(cat),build_seconds=time.monotonic()-start,binary_sha256=phys.digest(args.binary))\n    phys.write_json(out.with_suffix(\".model.json\"),info)\n    proc=subprocess.run([str(args.binary.resolve()),str(packet),\"45\",\"0\",\"0\"],capture_output=True,text=True,check=True,timeout=55)\n    result=json.loads(proc.stdout);assert result[\"status\"] in (\"FOUND\",\"BUDGET\",\"EXHAUSTED\")\n    info.update(status=result[\"status\"],search=result,solver_incumbent=result[\"status\"]==\"FOUND\")\n    if info[\"solver_incumbent\"]:\n        ids=result[\"row_ids\"];assert len(set(ids))==len(ids) and all(0<=i<len(rows) for i in ids)\n        selected=[e for i in ids for e in rows[i][1]]\n        assert collections.Counter(a for a,b in selected)==collections.Counter(tails)\n        assert collections.Counter(b for a,b in selected)==collections.Counter(heads)\n        phys.save_incumbent(info,out,selected)\n    info[\"total_seconds\"]=time.monotonic()-start\n    phys.write_json(out.with_suffix(\".receipt.json\"),info)\n    print(json.dumps({k:info[k] for k in (\"status\",\"rows\",\"base_rows\",\"all_poles_complete\",\"rows_by_arity\",\"search\",\"exact_upper_verified\",\"cap_full_replay\")}),flush=True)\nif __name__==\"__main__\":\n    p=argparse.ArgumentParser()\n    for k in (\"C\",\"s\",\"z\",\"core\"):p.add_argument(k,type=int)\n    p.add_argument(\"--out\",type=pathlib.Path,required=True);p.add_argument(\"--binary\",type=pathlib.Path,required=True)\n    run(p.parse_args())\n"
def sha(b):return hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as work:
    tmp=pathlib.Path(work);opsdir=tmp/"ops";research=tmp/"research";init(opsdir);init(research)
    planner,_=read("tools/agent_claims.py","e35a3c93284ff4ffbcdafd125cdb357e8dfef850","03eace2012e8420453fafd4702a0f93d5927b545")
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
        out=root/"cap-search"/"successor-20261205t0638z"
        out.mkdir(exist_ok=False)
        (out/"claim.json").write_text(json.dumps(claim,indent=2)+"\n")
        (out/"frozen-inputs.json").write_text(json.dumps(deps,indent=2)+"\n")
        job=root/"cap-search/row-dlx/all_pole_mitm.py";assert not job.exists();job.write_text(JOB_SOURCE)
        shutil.copyfile(__file__,out/"guarded-runner.py")
        results=[]
        for C,s,z,core in [(90,14,24,3),(90,20,30,5)]:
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
                            if monotonic()-started>115:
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
        state["latest_pole_mitm_results"]="cap-search/successor-20261205t0638z/results.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]="Inspect the whole-pole MITM catalogue statistics and exact receipts; do not repeat these C90 alternate-core models unchanged. If a physical cap exists, obtain all lower witnesses and actual mixed-Q exporter/official checker/independent review. Otherwise improve incomplete-pole enumeration and prioritize the least-supported exact-cover slots. A truncated catalogue or budget supplies no unrestricted exclusion."
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# Whole-pole neutral-subset candidate search\n\nFrozen scoped checkpoint "+BASE+"; parent "+PARENT+". The new exact integer meet-in-the-middle catalogue allows both directions and all arities at each fully enumerated pole, retaining the prior compatible triple/quartet library at truncated poles. For a fixed pole, choosing at most one orientation per unordered span is necessary for a physical acyclic cap. Integer LCM weights give exact neutrality; independent rational checks validate every row, and four small Cartesian-product controls compare the enumerators. The existing rollback DLX checks physical acyclicity. No formal exclusion follows from any solver status in this packet. Exact candidate and 48-case replay, if present, are retained; no canonical proof/checker acceptance or publication is asserted.\n\nResults: \n\n"+json.dumps(results,indent=2)+"\n\nNext: "+state["next"]+"\n"
        (out/"REPORT.md").write_text(report)
        oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
        assert head(BRANCH)==BASE
        git(research,"add","--",str(job.relative_to(research)),str(out.relative_to(research)),DIR+"STATE.json")
        git(research,"commit","-q","-m","Enumerate whole neutral pole subsets for two alternate cores")
        c=git(research,"rev-parse","HEAD").stdout.strip()
        assert git(research,"rev-parse","HEAD^").stdout.strip()==BASE
        git(research,"push","origin","HEAD:refs/heads/"+BRANCH)
        assert head(BRANCH)==c
        p=str((out/"REPORT.md").relative_to(research));got,_=read(p,c);assert got==(out/"REPORT.md").read_bytes()
        checkpoint={"commit":c,"path":p};print("CHECKPOINT="+json.dumps(checkpoint),flush=True)
    finally:
        if generation is not None:print("RELEASE="+json.dumps(transition("release",checkpoint),sort_keys=True),flush=True)
