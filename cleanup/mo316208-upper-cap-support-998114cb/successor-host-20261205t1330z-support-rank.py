"""One-shot guarded successor: scoped cap construction, no root or publication mutations."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, sys, tempfile, urllib.request, traceback
REPO="tharunekam/math-work"
BASE="3a1413625c4656e7997bd154289983763a332654"
PARENT="a3289b66ed180d4eceab5be226c11a175bdf00ac"
OLD_CHECKPOINT={"commit":"3a1413625c4656e7997bd154289983763a332654","path":"cleanup/mo316208-upper-cap-support-998114cb/cap-search/successor-20261205t1257z/REPORT.md"}
OLD_BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
RUN="mo316208-cap-auto-20261205t1330z-support-rank"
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
    if parent["checkpoint"]["commit"]!=PARENT or parent["generation"]!=17 or parent["run_id"]!="w09-20261205t1108z-adic-core-successor": raise RuntimeError("Parent owner or checkpoint moved: review before work")
    # A newly staged or queued W09 continuation is an overlapping owner even
    # before its lease CAS. Check the exact latest known parent host and refs.
    known="refs/heads/research/agent-claims-host-w09-20261205t1108z"
    remote=git(opsdir,"ls-remote","--heads","origin","refs/heads/research/agent-claims-host-w09-*","refs/heads/research/math-fleet/w09").stdout.splitlines()
    refmap=dict((ref,sha) for sha,ref in (line.split() for line in remote))
    if refmap.get(known)!="4c7526068458e96c35fbaf01b305277047e1f297" or refmap.get("refs/heads/research/math-fleet/w09")!=PARENT or any(ref.startswith("refs/heads/research/agent-claims-host-w09-") and ref>known for ref in refmap):
        raise RuntimeError("New or changed W09 continuation ref")
    if claim:
        import urllib.parse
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
JOB_SOURCE="\"\"\"Independent incidence audit, exact singleton-support pruning, and row/arc rank CP-SAT.\"\"\"\nimport argparse, collections, hashlib, json, pathlib, time\nfrom fractions import Fraction\nfrom ortools.sat.python import cp_model\nimport run as native\nfrom tile_cap_search import compatible_with_chains\nphys=native.phys\ndef digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()\ndef solve(stem,out,seconds):\n    old=json.loads(stem.with_suffix(\".receipt.json\").read_text())\n    cat=stem.with_suffix(\".rows.json\");packet=stem.with_suffix(\".dlx\")\n    assert digest(cat)==old[\"row_catalog_sha256\"] and digest(packet)==old[\"packet_sha256\"]\n    assert old[\"all_poles_complete\"] and not old[\"exact_upper_verified\"]\n    rows=json.loads(cat.read_text())\n    C,s,z,core=[old[k] for k in (\"C\",\"shift\",\"sink\",\"core_id\")]\n    comp,nc,starts,ends,outs,ins=phys.free_chains(C,s,z,core)\n    tails,heads=sorted(outs),sorted(ins);n=len(tails)\n    assert tails==old[\"tail_labels\"] and heads==old[\"head_labels\"] and nc==old[\"chain_components\"]==n+5\n    assert [comp[a] for a in tails]==old[\"tail_components\"] and [comp[b] for b in heads]==old[\"head_components\"]\n    assert len({comp[a] for a in tails})==len({comp[b] for b in heads})==n\n    t={a:i for i,a in enumerate(tails)};h={b:n+i for i,b in enumerate(heads)}\n    cols=[];edges=[];inc=[0]*(2*n)\n    raw=[(a,b) for a in tails for b in heads if a!=b and comp[a]!=comp[b]]\n    allowed,_=phys.propagate(raw);allowed=set(allowed)\n    lines=packet.read_text().splitlines()\n    assert list(map(int,lines[0].split()))==[2*n,nc,len(rows)]\n    assert len(lines)==len(rows)+1 and len(rows)==old[\"rows\"]\n    for i,(S,rr) in enumerate(rows):\n        r=tuple(map(tuple,rr));assert all(a+b==S and (a,b) in allowed for a,b in r)\n        assert len({abs(b-a) for a,b in r})==len(r)\n        assert sum(Fraction(1,b-a) for a,b in r)==0 and compatible_with_chains(r,comp)\n        c=[t[a] for a,b in r]+[h[b] for a,b in r];assert len(set(c))==len(c)\n        expected=[len(c),len(r),*c,*[v for a,b in r for v in (comp[a],comp[b])]]\n        assert list(map(int,lines[i+1].split()))==expected\n        cols.append(c);edges.append(r)\n        for j in c:inc[j]|=1<<i\n    allmask=(1<<len(rows))-1;live=allmask;trace=[];rounds=[]\n    # A row is impossible if some uncovered slot has no row disjoint from it.\n    # Remove simultaneous batches against the preceding live set.\n    for step in range(6):\n        masks=[x&live for x in inc]\n        order=sorted(range(2*n),key=lambda j:masks[j].bit_count())\n        if not masks[order[0]]:break\n        # Limit to 24 least-supported columns; this is a safe weaker test.\n        focus=order[:24];remove=0;witness=[]\n        rest=live\n        while rest:\n            b=rest&-rest;rest^=b;i=b.bit_length()-1\n            conflict=0\n            for j in cols[i]:conflict|=masks[j]\n            for j in focus:\n                if j not in cols[i] and not (masks[j]&~conflict):\n                    remove|=b;witness.append([i,j]);break\n        # Independent explicit overlap test on representative eliminations,\n        # and exact bitset replay of every certificate.\n        for i,j in witness:\n            assert j not in cols[i] and live>>i&1\n            union=0\n            for k in cols[i]:union|=inc[k]\n            assert not (inc[j]&live&~union)\n        for i,j in witness[:12]:\n            rem=masks[j]\n            while rem:\n                bit=rem&-rem;rem^=bit\n                assert set(cols[i])&set(cols[bit.bit_length()-1])\n        trace.append(witness);rounds.append(dict(round=step,removed=remove.bit_count(),focus=focus,least_before=masks[order[0]].bit_count()))\n        live &= ~remove\n        if not remove:break\n    ids=[i for i in range(len(rows)) if live>>i&1]\n    support=[(x&live).bit_count() for x in inc]\n    info=dict(C=C,shift=s,sink=z,core_id=core,source_catalog_sha256=digest(cat),source_packet_sha256=digest(packet),source_receipt_sha256=digest(stem.with_suffix(\".receipt.json\")),source_sha256=digest(pathlib.Path(__file__)),rows=len(rows),retained_rows=len(ids),pruning_rounds=rounds,least_supported_slots=sorted(enumerate(support),key=lambda x:x[1])[:24],all_poles_complete=True,formal_exclusion=False,full_problem_solved=False,exact_upper_verified=False,cap_full_replay=False,solver_incumbent=False,solver=\"primitive row exact cover with singleton-support cuts and arc topological ranks\")\n    out.with_suffix(\".pruning.json\").write_text(json.dumps(trace,separators=(\",\",\":\"))+\"\\n\")\n    info[\"pruning_sha256\"]=digest(out.with_suffix(\".pruning.json\"))\n    if not min(support):\n        info[\"status\"]=\"ZERO_SLOT_AFTER_EXACT_PRUNING\"\n    else:\n        model=cp_model.CpModel()\n        rv={i:model.NewBoolVar(\"r\"+str(i)) for i in ids}\n        bycol=[[] for _ in inc];byarc=collections.defaultdict(list)\n        for i in ids:\n            for j in cols[i]:bycol[j].append(rv[i])\n            for e in edges[i]:byarc[e].append(rv[i])\n        for vv in bycol:model.AddExactlyOne(vv)\n        rank=[model.NewIntVar(0,nc-1,\"rank\"+str(k)) for k in range(nc)]\n        for (a,b),vv in sorted(byarc.items()):\n            av=model.NewBoolVar(\"arc\"+str(a)+\"_\"+str(b))\n            model.Add(sum(vv)==av)\n            model.Add(rank[comp[b]]>=rank[comp[a]]+1).OnlyEnforceIf(av)\n        # Every selected real edge increases rank. Conversely every acyclic\n        # finite directed graph has an integer topological rank in this range.\n        assert not model.Validate(),model.Validate()\n        info.update(arc_variables=len(byarc),variables=len(model.Proto().variables),constraints=len(model.Proto().constraints),seconds_requested=seconds)\n        out.with_suffix(\".model.json\").write_text(json.dumps(info,indent=2)+\"\\n\")\n        solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=seconds\n        solver.parameters.num_search_workers=2;solver.parameters.random_seed=316208\n        st=solver.Solve(model);info[\"status\"]=solver.StatusName(st)\n        info[\"solver_stats\"]=solver.ResponseStats()\n        if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):\n            chosen=[i for i in ids if solver.Value(rv[i])]\n            selected=[e for i in chosen for e in edges[i]]\n            assert collections.Counter(a for a,b in selected)==collections.Counter(tails)\n            assert collections.Counter(b for a,b in selected)==collections.Counter(heads)\n            assert compatible_with_chains(selected,comp)\n            info[\"solver_incumbent\"]=True;info[\"row_ids\"]=chosen\n            phys.save_incumbent(info,out,selected)\n    phys.write_json(out.with_suffix(\".receipt.json\"),info)\n    print(json.dumps({k:info[k] for k in (\"status\",\"rows\",\"retained_rows\",\"pruning_rounds\",\"exact_upper_verified\",\"cap_full_replay\")}),flush=True)\nif __name__==\"__main__\":\n    p=argparse.ArgumentParser();p.add_argument(\"stem\",type=pathlib.Path);p.add_argument(\"--out\",required=True,type=pathlib.Path);p.add_argument(\"--seconds\",type=float,default=45)\n    a=p.parse_args();solve(a.stem,a.out,a.seconds)\n"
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
        if p.is_file() and (p.suffix in (".py",".cpp",".dlx") or p.name.endswith(".rows.json") or p.name.endswith(".model.json") or "receipt" in p.name or "results.json"==p.name or p.name=="large-row-attempts.json" or p.name.endswith(".md") or p.name.endswith(".json") and any(d in p.parts for d in ("allowed-upper","triage-upper","cap-prefix-review"))):
            rel=str(p.relative_to(research));raw=p.read_bytes()
            assert git(research,"rev-parse",BASE+":"+rel).stdout.strip()==blob(raw)
            deps[rel]=sha(raw)
            if p.name.endswith(".receipt.json") or p.name in ("results.json","large-row-attempts.json"):
                v=json.loads(raw)
                if isinstance(v,dict):assert not v.get("exact_upper_verified",False) and not v.get("cap_full_replay",False)
    print("FROZEN_INPUTS="+str(len(deps)),flush=True)
    subprocess.run([sys.executable,"-c","import numpy, scipy, ortools; print(numpy.__version__,scipy.__version__,ortools.__version__)"],check=True,env=env)
    generation=None;checkpoint=OLD_CHECKPOINT
    try:
        claim=transition("claim")
        out=root/"cap-search"/"successor-20261205t1330z"
        out.mkdir(exist_ok=False)
        (out/"claim.json").write_text(json.dumps(claim,indent=2)+"\n")
        (out/"frozen-inputs.json").write_text(json.dumps(deps,indent=2)+"\n")
        job=root/"cap-search/row-dlx/support_rank.py";assert not job.exists();job.write_text(JOB_SOURCE)
        shutil.copyfile(__file__,out/"guarded-runner.py")
        results=[]
        for C,s,z,core in [(90,14,24,3),(90,20,30,5)]:
            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
            assert head(BRANCH)==BASE
            # Verify all source inputs immediately before each execution.
            for rel,h in deps.items():assert sha((research/rel).read_bytes())==h
            stem=out/f"C{C}-core{core}-s{s}-z{z}"
            source=root/"cap-search/successor-20261205t1257z"/stem.name
            cmd=[sys.executable,str(job),str(source),"--out",str(stem),"--seconds","45"]
            started=monotonic()
            with stem.with_suffix(".stdout").open("w") as so,stem.with_suffix(".stderr").open("w") as se:
                proc=subprocess.Popen(cmd,cwd=root,env=env,stdout=so,stderr=se)
                try:
                    while proc.poll() is None:
                        try:proc.wait(timeout=12)
                        except subprocess.TimeoutExpired:
                            oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
                            if monotonic()-started>150:
                                proc.kill();proc.wait();break
                finally:
                    if proc.poll() is None:proc.kill();proc.wait()
            receipt=stem.with_suffix(".receipt.json")
            row={"command":[str(x).replace(str(research)+"/","").replace(str(tmp)+"/","") for x in cmd],"exit_code":proc.returncode,"elapsed":monotonic()-started}
            if receipt.exists():
                v=json.loads(receipt.read_text());row.update({k:v.get(k) for k in ("status","rows","retained_rows","pruning_rounds","all_poles_complete","exact_upper_verified","cap_full_replay","formal_exclusion")})
            else:row.update(status="INTERRUPTED_OR_ERROR_NO_RECEIPT",formal_exclusion=False,exact_upper_verified=False,cap_full_replay=False)
            results.append(row);print("RESULT="+json.dumps(row),flush=True)
            if row["cap_full_replay"]:
                q=subprocess.run([sys.executable,str(root/"cap-prefix-review/export_mixed_q.py"),str(stem.with_suffix(".replay.json")),"--out",str(out/"mo-316208.lean")],cwd=root,env=env,capture_output=True,text=True,timeout=50)
                (out/"export.stdout").write_text(q.stdout);(out/"export.stderr").write_text(q.stderr)
                row["export_exit"]=q.returncode
                break
            if row["exact_upper_verified"]:break
        (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
        state["latest_support_rank_results"]="cap-search/successor-20261205t1330z/results.json"
        state["upper_cap_found"]=any(r["exact_upper_verified"] for r in results)
        state["next"]="Review the exact singleton-support deletion certificates and independent row/arc rank model. Do not repeat unchanged C90 configurations; next prioritize a new core/width or generation of neutral rows conditioned on rare slots. Any positive cap needs all 48 actual paths, stock checker and independent review."
        (root/"STATE.json").write_text(json.dumps(state,indent=2)+"\n")
        report="# Independent primitive-row incidence audit and support/rank search\n\nFrozen checkpoint "+BASE+"; parent "+PARENT+". Every archived row is checked with Fraction and reconstructed slot/component packet equality. For a selected row R, every other slot outside R must be covered by a row disjoint from R. If all currently live rows at such a slot intersect R, R is impossible. Simultaneous deletions use the preceding live set, so induction preserves every exact cover. Six passes over the 24 rarest slots give a sound but incomplete pruning test; each removal is retained with an exact witness and replayed. The new CP-SAT encoding selects one row per physical slot, links each real arc to the sum of its row selections, and forces an increasing topological rank along selected arcs. Acyclicity is equivalent to existence of a rank in 0..nc-1; no virtual routing restrictions are added. This is an independent model of the frozen row catalogue, not a new proof of catalogue completeness or a formal nonexistence result. All solver failures and time limits remain diagnostic.\n\nResults:\n\n"+json.dumps(results,indent=2)+"\n\nNext: "+state["next"]+"\n"
        (out/"REPORT.md").write_text(report)
        oh,lh,a,ab,b,bb=current();guard(json.loads(a),json.loads(b),dt.datetime.now(dt.UTC),False)
        assert head(BRANCH)==BASE
        git(research,"add","--",str(job.relative_to(research)),str(out.relative_to(research)),DIR+"STATE.json")
        git(research,"commit","-q","-m","Audit primitive rows and strengthen exact cover with singleton support and arc ranks")
        c=git(research,"rev-parse","HEAD").stdout.strip()
        assert git(research,"rev-parse","HEAD^").stdout.strip()==BASE
        git(research,"push","origin","HEAD:refs/heads/"+BRANCH)
        assert head(BRANCH)==c
        p=str((out/"REPORT.md").relative_to(research));got,_=read(p,c);assert got==(out/"REPORT.md").read_bytes()
        checkpoint={"commit":c,"path":p};print("CHECKPOINT="+json.dumps(checkpoint),flush=True)
    finally:
        if generation is not None:print("RELEASE="+json.dumps(transition("release",checkpoint),sort_keys=True),flush=True)
