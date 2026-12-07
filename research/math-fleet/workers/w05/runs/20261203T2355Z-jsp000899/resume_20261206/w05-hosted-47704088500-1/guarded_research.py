"""One-shot W05 finite research. Only the two named lease records may change.
All registry bytes are checked against immutable Git objects. No external filing.
"""
import base64, datetime as dt, hashlib, importlib.util, json, os, pathlib, subprocess, sys, time, traceback, urllib.request, urllib.error, multiprocessing as mp
from collections import Counter, deque
from itertools import combinations

BASE="https://api.github.com/repos/tharunekam/math-work/"
OP="agent-operations"; FL="math-fleet-control"; WB="research/math-fleet/w05"
OPP="research/agent-operations/CONTROL.json"; FLP="research/math-fleet/CONTROL.json"
W="research/math-fleet/workers/w05/"
R=W+"runs/20261203T2355Z-jsp000899/"
P=R+"resume_20261205/guarded_256_33/"
PARENT="0cd87d25201591c044ca6ef8015b82d450a83f90"
KEY="lefttosolve:JSP-000899"
RUN="w05-hosted-"+os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]
OUT=pathlib.Path("w05-evidence"); OUT.mkdir(exist_ok=True)
START=time.monotonic()
events=[]
def log(kind,**kw):
    a={"kind":kind,"at":now(),**kw};events.append(a)
    (OUT/"coordination-receipt.json").write_text(json.dumps(events,indent=2)+"\n")
    print(json.dumps(a),flush=True)
def now(): return dt.datetime.now(dt.timezone.utc).isoformat().replace("+00:00","Z")
def blob(raw):return hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
def dump(a):return (json.dumps(a,indent=2,sort_keys=True,ensure_ascii=False)+"\n").encode()
def api(path,method="GET",data=None):
    req=urllib.request.Request(BASE+path,data=None if data is None else json.dumps(data).encode(),method=method,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json"})
    with urllib.request.urlopen(req,timeout=35) as res:return json.load(res)
def head(branch):return api("git/ref/heads/"+branch)["object"]["sha"]
def file(ref,path,expected=None):
    o=api("contents/"+path+"?ref="+ref)
    assert o["type"]=="file" and o["path"]==path and o["encoding"]=="base64"
    b=base64.b64decode(o["content"]);assert blob(b)==o["sha"]
    if expected is not None:assert o["sha"]==expected
    return b,o["sha"]
def snapshot(branch,path):
    h=head(branch);b,s=file(h,path);return h,b,s,json.loads(b)
def alive(exp):return bool(exp) and dt.datetime.fromisoformat(exp.replace("Z","+00:00"))>dt.datetime.now(dt.timezone.utc)
def load_module(name,ref,path,sha=None):
    b,s=file(ref,path,sha);p=OUT/(name+".py");p.write_bytes(b)
    spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec);sys.modules[name]=m;spec.loader.exec_module(m)
    return m
def create_commit(branch,h,files,message):
    base=api("git/commits/"+h)["tree"]["sha"];rows=[]
    for p,b in files.items():
        s=api("git/blobs","POST",{"content":base64.b64encode(b).decode(),"encoding":"base64"})["sha"]
        assert s==blob(b);rows.append({"path":p,"mode":"100644","type":"blob","sha":s})
    t=api("git/trees","POST",{"base_tree":base,"tree":rows})["sha"]
    c=api("git/commits","POST",{"message":message,"tree":t,"parents":[h]})["sha"]
    if head(branch)!=h: return None
    # An ordinary non-force update to a direct child cannot overwrite a concurrent
    # advance. The exact preflight head and resulting immutable bytes are checked.
    err=None
    try: api("git/refs/heads/"+branch,"PATCH",{"sha":c,"force":False})
    except Exception as e: err=str(e)
    # Reconcile an ambiguous write before any retry. If a later unrelated commit
    # advanced the branch, the proposed commit must be its ancestor.
    for attempt in range(3):
        try:
            current=head(branch)
            landed=current==c or (current!=h and api("compare/"+c+"..."+current)["status"] in ("ahead","identical"))
            if landed:
                for p,b in files.items():assert file(c,p,blob(b))[0]==b
                log("commit_readback",branch=branch,expected_head=h,commit=c,current_head=current,blobs={p:blob(b) for p,b in files.items()},transport_error=err)
                return c
            log("cas_not_landed",branch=branch,expected=h,current=current,proposed=c,error=err)
            return None
        except Exception:
            if attempt==2:raise
            time.sleep(2)
def ownership():
    o=snapshot(OP,OPP);f=snapshot(FL,FLP);return o,f
def active_ours(o,f):
    a=o[3]["tasks"][KEY];b=f[3]["workers"]["w05"];l=b.get("lease") or {}
    return a.get("run_id")==RUN and alive(a.get("expires_at")) and l.get("run_id")==RUN and alive(l.get("expires_at"))
def change(which,op,checkpoint=None):
    for attempt in range(8):
        o,f=ownership()
        a=o[3]["tasks"][KEY];b=f[3]["workers"]["w05"];l=b.get("lease") or {}
        if which=="operations":
            if op=="claim":
                if alive(a.get("expires_at")) or alive(l.get("expires_at")):return False
            elif a.get("run_id")!=RUN or not alive(a.get("expires_at")):return False
            action={"op":op,"track":"lefttosolve","task":"JSP-000899","run_id":RUN,"now":now()}
            if op!="claim":action["generation"]=a["generation"]
            if checkpoint:action["checkpoint"]=checkpoint
            h,raw,s,state=o
            kw={"legacy_raw":f[1],"legacy_head":f[0],"legacy_blob":f[2]}
            proposal=claims.plan(raw,action,h,s,**kw)
            assert proposal==claims.plan(raw,action,h,s,**kw)
            if not proposal["changed"]:log("operations_unchanged",status=proposal["status"]);return False
            new=proposal["content"].encode();assert blob(new)==proposal["new_blob"]
            n=json.loads(new);assert n["revision"]==state["revision"]+1
            assert {k:v for k,v in n["tasks"].items() if k!=KEY}=={k:v for k,v in state["tasks"].items() if k!=KEY}
            c=create_commit(OP,h,{OPP:new},f"W05 {op} {RUN}")
            if c:log("ownership_transition",registry=which,action=op,generation=n["tasks"][KEY]["generation"],revision=n["revision"],commit=c);return True
        else:
            if op=="acquire":
                if a.get("run_id")!=RUN or not alive(a.get("expires_at")) or alive(l.get("expires_at")):return False
            elif l.get("run_id")!=RUN or not alive(l.get("expires_at")):return False
            action={"op":op,"worker":"w05","run_id":RUN,"now":now()}
            if op!="acquire":action["worker_generation"]=b["generation"]
            if op=="finish":action["reason"]="Durable guarded W05 checkpoint or failed-attempt evidence preserved; no external submission."
            h,raw,s,state=f;assert coord.git_blob_sha(raw.decode())==s
            proposal=coord.plan(state,action,s,h)
            assert coord.verify_proposal(proposal,state,s,h)["valid_for_snapshot"]
            if not proposal["result"]["changed"]:log("fleet_unchanged",outcome=proposal["result"]["outcome"]);return False
            n=proposal["proposed_state"];new=proposal["proposed_content"].encode()
            assert blob(new)==proposal["confirmation"]["control_blob_sha"] and n["targets"]==state["targets"]
            assert {k:v for k,v in n["workers"].items() if k!="w05"}=={k:v for k,v in state["workers"].items() if k!="w05"}
            c=create_commit(FL,h,{FLP:new},f"W05 {op} {RUN}")
            if c:log("ownership_transition",registry=which,action=op,generation=n["workers"]["w05"]["generation"],revision=n["revision"],commit=c);return True
        time.sleep(0.5)
    return False
def check_ours():
    o,f=ownership();assert active_ours(o,f),"ownership lost"
    return o,f
def heartbeat():
    assert change("operations","heartbeat")
    assert change("fleet","heartbeat")
    check_ours()
def path_lengths(J,K,w):
    """Second construction: direct unique tree path, not rooted coordinates."""
    N=13;adj=[[] for _ in range(N)]
    for i in range(N):
        for j in ([(i+6)%N] if (i-6)%N not in J else [])+([(i+5)%N] if i in J and not (K>>i&1) else []):
            adj[i].append(j);adj[j].append(i)
    for i in range(N):adj[i].sort(key=lambda j:(j-i)%N)
    labs=sorted(set(w)-{"0"});out={}
    for a,b in combinations(range(N),2):
        todo=deque([(a,)]);seen={a};p=None
        while todo:
            u=todo.popleft()
            if u[-1]==b:p=u;break
            for v in adj[u[-1]]:
                if v not in seen:seen.add(v);todo.append(u+(v,))
        if p is None:continue
        h=[0,0];terms=[(0,0)]
        for i in range(1,len(p)-1):
            fan=adj[p[i]];j,k=fan.index(p[i-1]),fan.index(p[i+1])
            for l in range(min(j,k),max(j,k)):h[labs.index(w[fan[l]])]+=1 if k>j else -1
            terms.append(tuple(h))
        v=Counter()
        for i,e in enumerate(terms):
            for j,f in enumerate(terms):
                h=tuple(u-v for u,v in zip(e,f));v[min(h,tuple(-u for u in h))]+=(-1)**(i+j)
        key=(a,b-a) if b-a<=6 else (b,N+a-b)
        out[key]=tuple(sorted((h,c) for h,c in v.items() if c))
    return out
def child(q,J,K,w,r):
    try:
        assert path_lengths(J,K,w)==audit.coordinate_lengths(J,K,w)
        counts,surv=audit.verify(J,K,w,r);q.put({"counts":dict(counts),"survivors":surv,"path_crosscheck":True})
    except BaseException:q.put({"error":traceback.format_exc()})
def word(J,K,w,r):
    ctx=mp.get_context("fork");q=ctx.Queue();p=ctx.Process(target=child,args=(q,J,K,w,r));p.start()
    try:
        z=q.get(timeout=215);p.join(5)
        if p.is_alive():p.terminate();p.join()
        z["process_exit_code"]=p.exitcode
        if p.exitcode!=0:z["error"]="word process did not exit cleanly"
        return z
    except Exception:
        p.terminate();p.join();return {"timeout":True,"unresolved":True,"process_exit_code":p.exitcode}
def research():
    # Only previously interrupted CP40 rows. No completed assignment is recredited.
    check_ours()
    global audit
    audit=load_module("audit_256",PARENT,P+"audit_256.py","c45d375119571d8437c64384377a27fd10604e4f")
    cp=json.loads(file(PARENT,R+"CHECKPOINT-40.json","a78e2dc22c9a0c3dc1b6ad1c12e288a6b1f6586c")[0])
    raw,prior_blob=file(PARENT,cp["results_path"],"50fed7264de8a6dd8985d4d4b846573fe3a55b0a")
    past=json.loads(raw)
    pending=json.loads(file(PARENT,cp["pending_input_path"])[0])
    def key(z):return (tuple(z["J"]),z["mask"],z["word"])
    index={key(z):z for z in pending}
    assert len(pending)==len(index)==179 and len(past)==149 and len({key(z) for z in past})==149
    assert all(key(z) in index and z["ranks"]==index[key(z)]["ranks"] and z["arity"]==index[key(z)]["arity"] for z in past)
    retries=[z for z in past if z.get("timeout") is True or z.get("error")]
    assert len(retries)==8 and all(z["arity"]==2 and z.get("process_exit_code")!=0 and not z.get("counts") for z in retries)
    selected=[(tuple(z["J"]),z["mask"],z["word"],z["ranks"]) for z in retries]
    (OUT/"retry-input41.json").write_bytes(dump(retries))
    results=[];last=time.monotonic()
    # 40-minute workflow cap; reserve at least eight minutes for checkpoint and release.
    for J,K,w,r in selected:
        if time.monotonic()-START>2000:break
        if time.monotonic()-last>120:heartbeat();last=time.monotonic()
        z=word(J,K,w,r)
        row={"J":J,"mask":K,"word":w,"ranks":r,"arity":len(set(w)-{"0"}),**z}
        results.append(row);print(json.dumps(row),flush=True)
        (OUT/"retry-results41.json").write_bytes(dump(results))
    check_ours()
    counts=Counter();excluded=[];openrows=[]
    for row in results:
        counts.update(row.get("counts",{}))
        ok=row.get("process_exit_code")==0 and row.get("path_crosscheck") is True and not row.get("error") and not row.get("timeout") and not row.get("survivors") and not row.get("counts",{}).get("unresolved")
        (excluded if ok else openrows).append(row)
    d=R+"resume_20261206/"+RUN+"/"
    evidence={"checkpoint":41,"parent":PARENT,"run_id":RUN,"target":"JSP-000899","formal_target":"Erdos1082.erdos_1082.parts.i",
      "scope":"n=18 exactly 13 diameter endpoints; retry only eight interrupted CP40 binary (2,5,6) words with extended per-word cap",
      "prior_exclusions_not_recredited":True,"interrupted_input_count":8,"retry_words_attempted":len(results),
      "retry_words_excluded_conditionally":len(excluded),"retry_words_unresolved":len(openrows),
      "retry_words_unattempted":8-len(results),"counts":dict(counts),"new_complete_blocks":[],
      "conditional_frontier_if_prior_integrated":81,"full_eighteen_site_case_solved":False,"full_target_lean_checked":False,
      "whole_problem_solved":False,"partial_lean_sources_checked":13,"submitted":False,
      "prior_results_blob":prior_blob,"report":"TWO-FIVE-SIX-INTERRUPTED-RETRIES-41.md",
      "results_path":d+"retry-results41.json","source_path":d+"guarded_research.py","retry_input_path":d+"retry-input41.json"}
    report=f"""# W05 checkpoint 41: interrupted binary words

Exact JSP-000899 / Erdős 1082(i). Parent {PARENT}. The eight input rows are the interrupted CP40 processes, checked against the immutable 179-row input and 149-row result set. No completed CP40 or earlier word is recredited. Per-word timeout increased from 65 to 215 seconds; only completed exact computations with independent path reconstruction and no survivors count as conditional exclusions.

Attempted {len(results)} of 8, newly excluded conditionally {len(excluded)}, unresolved {len(openrows)}, not attempted {8-len(results)}. Assignment counts: {dict(counts)}. Nonzero exits and timeouts remain unresolved. No complete graph block, full n=18 proof, full target Lean result, submission or award. Prior conditional 81-pattern frontier unchanged pending integration.
"""
    state=json.loads(file(PARENT,W+"STATE.json")[0]);state["updated_at"]=now();state["status"]="paused_checkpointed";state["active_run"]=RUN
    state["evidence"]["checkpoint41"]=evidence;state["checkpoint"]=R+evidence["report"]
    state["research_status"]="Checkpoint 41: retry interrupted CP40 binary words; original target open."
    state["next_action"]="Review CP41 exact records, integrate complete blocks only after independent certificates, then handle remaining unresolved assignments and ternary words."
    (OUT/"CHECKPOINT-41.json").write_bytes(dump(evidence));(OUT/"report.md").write_text(report)
    if not results:log("no_new_results");return None
    assert head(WB)==PARENT
    files={R+"CHECKPOINT-41.json":dump(evidence),R+evidence["report"]:report.encode(),W+"STATE.json":dump(state),
       d+"retry-results41.json":(OUT/"retry-results41.json").read_bytes(),d+"retry-input41.json":(OUT/"retry-input41.json").read_bytes(),
       d+"guarded_research.py":pathlib.Path(__file__).read_bytes(),d+"coordination-receipt-before-release.json":(OUT/"coordination-receipt.json").read_bytes()}
    check_ours();c=create_commit(WB,PARENT,files,"W05 checkpoint 41: interrupted CP40 binary word retries")
    if c is None:raise RuntimeError("W05 checkpoint CAS rejected; preserve artifact")
    log("research_checkpoint",commit=c,words=len(results),excluded=len(excluded))
    return {"commit":c,"path":R+"CHECKPOINT-41.json"}

claims=load_module("agent_claims","0b8aa0c96d5f069a8ab7199c71a415a95df801fe","tools/agent_claims.py","64238cfd456f6017c3e78dbf0747b44ac0cb435d")
coord=load_module("coordination","67ae198647636cb96013e3aeea4addfb8be1157d","research/math-fleet/tools/coordination.py","065eb9ba371c29a2939d478e430c22b78ea36a1b")
checkpoint=None
try:
    o,f=ownership()
    a=o[3]["tasks"][KEY];b=f[3]["workers"]["w05"];l=b.get("lease") or {}
    log("initial",ops_head=o[0],ops_blob=o[2],operations=a,fleet_head=f[0],fleet_blob=f[2],worker=b,worker_branch=head(WB))
    if head(WB)!=PARENT or alive(a.get("expires_at")) or alive(l.get("expires_at")):
        log("deferred",reason="active owner or newer durable checkpoint")
    elif change("operations","claim") and change("fleet","acquire"):
        check_ours();checkpoint=research()
    else:log("deferred",reason="dual acquisition did not pass")
except BaseException:
    (OUT/"failed-attempt.txt").write_text(traceback.format_exc());print(traceback.format_exc(),flush=True)
    raise
finally:
    # Always reconcile current ownership first; do not adopt or release another run.
    try:
        o,f=ownership()
        l=f[3]["workers"]["w05"].get("lease") or {}
        if l.get("run_id")==RUN and alive(l.get("expires_at")):assert change("fleet","finish")
    finally:
        o,f=ownership();a=o[3]["tasks"][KEY]
        if a.get("run_id")==RUN and alive(a.get("expires_at")):assert change("operations","release",checkpoint)
        o,f=ownership();log("final",operations=o[3]["tasks"][KEY],worker=f[3]["workers"]["w05"],checkpoint=checkpoint)
