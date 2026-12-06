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
PARENT="66704caee141bd92cd12b2fa494c458b84f26486"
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
        z=q.get(timeout=65);p.join(5)
        if p.is_alive():p.terminate();p.join()
        z["process_exit_code"]=p.exitcode
        if p.exitcode!=0:z["error"]="word process did not exit cleanly"
        return z
    except Exception:
        p.terminate();p.join();return {"timeout":True,"unresolved":True,"process_exit_code":p.exitcode}
def research():
    # New disjoint screening only: exclude all words previously attempted by CP33,
    # and the four complete CP32 blocks. Never recalculate or recredit old exclusions.
    check_ours()
    global audit
    audit=load_module("audit_256",PARENT,P+"audit_256.py")
    cp33=json.loads(file(PARENT,R+"CHECKPOINT-33.json")[0])
    raw,_=file(PARENT,cp33["results_path"].rsplit("/",1)[0]+"/pair256_rank_output.txt")
    assert hashlib.sha256(raw).hexdigest()=="c33ff14990d041d973ae27f76389901d0cbf69fb6a960076744fc0ededc7e81e"
    past=json.loads(file(PARENT,cp33["results_path"],"44420e402e03eee216aa0f13e2d1b5f87239852a")[0])
    old={(tuple(r["J"]),r["mask"],r["word"]) for r in past}
    assert len(past)==len(old)==57
    finished32={((0,1,2,3,5),38),((0,1,2,4,5),19),((0,1,2,4,5),38),((0,1,2,4,5),50)}
    blocks={};seen32=0;allrows=[]
    for line in raw.decode().splitlines():
        if line.startswith("shape "):
            _,j,_,k=line.split();J=tuple(map(int,j.rstrip(",").split(",")));K=int(k)
            blocks[(J,K)]=[]
        else:
            _,w,_,r=line.split();key=(J,K,w)
            assert key not in {z[:3] for z in allrows}
            allrows.append((J,K,w,r));blocks[(J,K)].append((w,r))
            if (J,K) in finished32:seen32+=1
    assert len(allrows)==262 and seen32==26
    assert old<={z[:3] for z in allrows}
    assert not any(k[:2] in finished32 for k in old)
    pending=[z for z in allrows if z[:2] not in finished32 and z[:3] not in old]
    assert len(pending)==179
    classes=Counter(len(set(z[2])-{"0"}) for z in pending)
    assert classes=={1:8,2:141,3:30},classes
    perblock=Counter(z[:2] for z in pending)
    selected=sorted((z for z in pending if len(set(z[2])-{"0"})<=2),
      key=lambda z:(len(set(z[2])-{"0"}),perblock[z[:2]],z[:2],z[2]))
    assert len(selected)==149
    (OUT/"pending-input40.json").write_bytes(dump([{"J":J,"mask":K,"word":w,"ranks":r,"arity":len(set(w)-{"0"})} for J,K,w,r in pending]))
    results=[];last=time.monotonic()
    # 40-minute workflow cap; reserve at least eight minutes for checkpoint and release.
    for J,K,w,r in selected:
        if time.monotonic()-START>1800:break
        if time.monotonic()-last>200:heartbeat();last=time.monotonic()
        z=word(J,K,w,r)
        row={"J":J,"mask":K,"word":w,"ranks":r,"arity":len(set(w)-{"0"}),**z}
        results.append(row);print(json.dumps(row),flush=True)
        (OUT/"new-word-results40.json").write_bytes(dump(results))
    check_ours()
    counts=Counter();excluded=[];openrows=[]
    for row in results:
        counts.update(row.get("counts",{}))
        ok=row.get("process_exit_code")==0 and row.get("path_crosscheck") is True and not row.get("error") and not row.get("timeout") and not row.get("survivors") and not row.get("counts",{}).get("unresolved")
        (excluded if ok else openrows).append(row)
    d=R+"resume_20261206/"+RUN+"/"
    evidence={"checkpoint":40,"parent":PARENT,"run_id":RUN,"target":"JSP-000899","formal_target":"Erdos1082.erdos_1082.parts.i",
      "scope":"n=18 exactly 13 diameter endpoints; disjoint unscreened (2,5,6) unary and binary words; inherited rank reduction",
      "prior_exclusions_not_recredited":True,"initial_unscreened_by_arity":dict(classes),"new_words_attempted":len(results),
      "new_words_excluded_conditionally":len(excluded),"new_words_unresolved":len(openrows),
      "unattempted_words":len(pending)-len(results),"counts":dict(counts),"new_complete_blocks":[],
      "conditional_frontier_if_prior_integrated":81,"full_eighteen_site_case_solved":False,"full_target_lean_checked":False,
      "whole_problem_solved":False,"partial_lean_sources_checked":13,"submitted":False,
      "rank_input_sha256":hashlib.sha256(raw).hexdigest(),"prior_word_results_blob":"44420e402e03eee216aa0f13e2d1b5f87239852a",
      "report":"TWO-FIVE-SIX-UNSCREENED-WORDS-40.md","results_path":d+"new-word-results40.json","source_path":d+"guarded_research.py","pending_input_path":d+"pending-input40.json"}
    report=f"""# W05 checkpoint 40: disjoint unscreened (2,5,6) words

Exact JSP-000899 / Erdős 1082(i). Parent {PARENT}. The archived rank input contains 262 words; CP32 covered 26 and CP33 attempted 57, leaving 179 disjoint new inputs (8 unary, 141 binary, 30 ternary). This run screened unary first and binary next using the inherited exact sign/equality/Gram engine and independent direct path vs rooted-coordinate expression check. No CP32 or CP33 word is recredited. Ternary words are not passed to the two-variable engine.

New words attempted {len(results)}, conditionally excluded {len(excluded)}, unresolved or failed {len(openrows)}, not yet attempted {len(pending)-len(results)}. Exact rank-assignment counts: {dict(counts)}. Every timeout/nonzero exit is preserved, not a pass. Full geometric provenance, historical integration and independent certificate review remain outstanding. No new complete graph block is credited in this checkpoint; conditional 81-pattern frontier unchanged. No full n=18 result, original theorem, new Lean verification, filing or award.

Independent read-only CP39 audit at parent 66704caee141bd92cd12b2fa494c458b84f26486: archived result blob 35e283dd6e4e8213e37d559ecb5388f0c225d077 and CP33 blob 44420e402e03eee216aa0f13e2d1b5f87239852a were checked in a separate arbitrary-precision integer implementation. 104 within-component polynomial reconstructions and 104 inherited rank interval checks agreed, as did all 384 tuple coverage checks and 2490 archived polynomial inputs. After substituting t=x^2, all common GCDs factored into powers of t, 1+t and (at two tuples) 3t-1. The remaining polynomials after rank-7 factor removal had nonnegative coefficients and were nonzero. The first verifier attempt failed to parse rational monic coefficients; rerun cleared denominators exactly and passed. This independent audit binds the actual remote CP39 records, not the completeness of the earlier geometric rank enumeration. It is not a new exclusion count.
"""
    state=json.loads(file(PARENT,W+"STATE.json")[0]);state["updated_at"]=now();state["status"]="paused_checkpointed";state["active_run"]=RUN
    state["evidence"]["checkpoint40"]=evidence;state["checkpoint"]=R+evidence["report"]
    state["research_status"]="Checkpoint 40: disjoint unscreened word continuation; original target open."
    state["next_action"]="Review CP40 exact word records, resume unattempted and unresolved disjoint words, handle ternary with a separate correct engine and integrate historical coverage."
    (OUT/"CHECKPOINT-40.json").write_bytes(dump(evidence));(OUT/"report.md").write_text(report)
    if not results:log("no_new_results");return None
    assert head(WB)==PARENT
    files={R+"CHECKPOINT-40.json":dump(evidence),R+evidence["report"]:report.encode(),W+"STATE.json":dump(state),
       d+"new-word-results40.json":(OUT/"new-word-results40.json").read_bytes(),d+"pending-input40.json":(OUT/"pending-input40.json").read_bytes(),
       d+"guarded_research.py":pathlib.Path(__file__).read_bytes(),d+"coordination-receipt-before-release.json":(OUT/"coordination-receipt.json").read_bytes()}
    check_ours();c=create_commit(WB,PARENT,files,"W05 checkpoint 40: disjoint unscreened rank-word continuation")
    if c is None:raise RuntimeError("W05 checkpoint CAS rejected; preserve artifact")
    log("research_checkpoint",commit=c,words=len(results),excluded=len(excluded))
    return {"commit":c,"path":R+"CHECKPOINT-40.json"}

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
