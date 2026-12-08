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
PARENT="cf7149ac5323605ee65efe96c7904247474ee08a"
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
    """CP42: exact direct-resultant verification of only the unfinished CP41 word.
    Selected quartet witnesses were found in a separate local quadratic-fiber
    calculation. Here rederive all rank assignments and use direct resultants.
    """
    from collections import defaultdict
    from itertools import product
    from math import prod
    from fractions import Fraction
    import sympy as S
    from sympy.polys.matrices import DomainMatrix
    check_ours()
    audit=load_module("audit_256",PARENT,P+"audit_256.py","c45d375119571d8437c64384377a27fd10604e4f")
    cp=json.loads(file(PARENT,R+"CHECKPOINT-41.json","95eccebcdc7420548930035b81eb6dc7ac8992f6")[0])
    raw,prior_blob=file(PARENT,cp["results_path"],"ba9afc78db907098cb9f980026f16fce8d09d2ae")
    previous=json.loads(raw)
    retry=json.loads(file(PARENT,cp["retry_input_path"],"070c6770cd0fa731fbf2bc730a104c4e41613a76")[0])
    key=lambda row:(tuple(row["J"]),row["mask"],row["word"],row["ranks"])
    assert len(previous)==len(retry)==8 and {key(z) for z in previous}=={key(z) for z in retry}
    unresolved=[z for z in previous if z.get("timeout") or z.get("error") or z.get("survivors")]
    assert len(unresolved)==1
    row=unresolved[0];J,K,w,r=key(row)
    assert (J,K,w)==((0,1,4),19,"0110100110220") and row.get("timeout") and row.get("process_exit_code")!=0
    assert len(r)==156 and r=="122334455788112234465788112335466788122435466788112435465788122334455688122334456677112234556677112344556688123344556788223344556677223344556688122334455688"
    x,y=audit.x,audit.y;P2=audit.P
    d=audit.coordinate_lengths(J,K,w)
    assert d==path_lengths(J,K,w)
    gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    groups=list(gs.items());assert len(groups)==8
    A=tuple(max(abs(h[i]) for f,_ in groups for h,c in f) for i in range(2))
    L=[sum((c*audit.num(h,A) for h,c in f),audit.Z) for f,_ in groups]
    ints={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    ranges=[range(max(ints[k][0] for k in ks),min(ints[k][1] for k in ks)+1) for f,ks in groups]
    assert len(set(L))==len(L), 'distinct distance expressions must have distinct numerator polynomials'
    F={(i,j):audit.stripped(a-b) for i,a in enumerate(L) for j,b in enumerate(L[:i])}
    def rational(t):return Fraction(int(t.p),int(t.q))
    def coeff(p):return [rational(p.nth(j)) for j in range(p.degree()+1)] if not p.is_zero else []
    def trim(a):
        while a and a[-1]==0:a.pop()
        return a
    def rem(a,b):
        a=a[:]
        while len(a)>=len(b):
            k=len(a)-len(b);c=a[-1]/b[-1]
            for i,v in enumerate(b):a[i+k]-=c*v
            trim(a)
        return a
    def gcd(a,b):
        while b:a,b=b,rem(a,b)
        return [c/a[-1] for c in a] if a else []
    def value(a,t):
        z=Fraction(0)
        for c in reversed(a):z=z*t+c
        return z
    def roots(p,u):
        if p.is_zero:return None
        # Strip roots at either excluded endpoint before Sturm variations.
        hi=rational(audit.H[u])
        for t in (Fraction(0),hi):
            f=S.Poly(u-S.Rational(t.numerator,t.denominator),u,domain=S.QQ)
            while p.degree()>0 and p.eval(t)==0:p=p.exquo(f)
        a=coeff(p);assert a and value(a,0) and value(a,hi)
        if len(a)==1:return 0
        b=[i*a[i] for i in range(1,len(a))];seq=[a,b]
        while True:
            c=[-z for z in rem(a,b)]
            if not c:break
            seq.append(c);a,b=b,c
        def variation(t):
            sig=[1 if v>0 else -1 for p in seq if (v:=value(p,t))!=0]
            return sum(a!=b for a,b in zip(sig,sig[1:]))
        n=variation(0)-variation(hi)
        assert n>=0
        return n
    def projected(p,q,t,u):
        res=S.Poly(S.resultant(p.as_expr(),q.as_expr(),t),u,domain=S.QQ)
        m,n=p.degree(t),q.degree(t);assert m+n>0
        bound=n*p.degree(u)+m*q.degree(u);assert res.is_zero or res.degree()<=bound
        pa,qa=S.Poly(p.as_expr(),t),S.Poly(q.as_expr(),t)
        aa=[S.Poly(pa.nth(j),u,domain=S.QQ) for j in range(m,-1,-1)]
        bb=[S.Poly(qa.nth(j),u,domain=S.QQ) for j in range(n,-1,-1)]
        ratio=None
        for v in range(bound+1):
            a=[p.eval(v) for p in aa];b=[p.eval(v) for p in bb]
            M=[[0]*k+a+[0]*(n-1-k) for k in range(n)]+[[0]*k+b+[0]*(m-1-k) for k in range(m)]
            det=S.QQ.to_sympy(DomainMatrix.from_Matrix(S.Matrix(M)).convert_to(S.QQ).det())
            rv=res.eval(v)
            if not rv:assert not det
            else:
                if ratio is None:ratio=det/rv;assert ratio in (1,-1)
                assert det==ratio*rv
        return res,int(bound+1)
    witness={
      (8,1,2,6,4,5,2,3):[(0,8,9,11),(1,2,3,11)],
      (8,1,2,7,4,5,2,3):[(0,7,9,11),(1,2,7,11)],
      (8,1,2,7,4,6,2,3):[(1,3,8,11),(1,3,9,11)],
      (8,1,2,7,5,6,2,3):[(0,7,8,9)],
      (8,1,2,7,6,5,2,3):[(0,7,8,9)]}
    pivot=P2(x**6*y**2+4*x**6/3-11*x**4*y**2/3-8*x**4/3+x**2*y**2/3+4*x**2/3-y**2/3)
    ledger=[];counts=Counter()
    for ranks in product(*ranges):
        signs=[(i,j,z) for (i,j),(z,p) in F.items() if z is not None and z!=((ranks[i]>ranks[j])-(ranks[i]<ranks[j]))]
        E=tuple(sorted({p for (i,j),(sg,p) in F.items() if ranks[i]==ranks[j]},key=str))
        record={"ranks":ranks}
        if signs:
            record.update(status="sign",witnesses=signs)
        elif ranks not in witness:
            found=None
            for p in E:
                vs=[v for v in (x,y) if p.degree(v)>0]
                if not vs and not p.is_zero:found={"method":"constant","polynomial":str(p.as_expr())};break
                if len(vs)==1 and roots(S.Poly(p.as_expr(),vs[0],domain=S.QQ),vs[0])==0:found={"method":"univariate","polynomial":str(p.as_expr())};break
            if found is None:
                for a,b in combinations(E,2):
                    for t,u in ((x,y),(y,x)):
                        if a.degree(t)+b.degree(t)==0:continue
                        candidate=S.Poly(S.resultant(a.as_expr(),b.as_expr(),t),u,domain=S.QQ)
                        if roots(candidate,u)==0:
                            p,n=projected(a,b,t,u);assert p==candidate
                            found={"method":"resultant","left":str(a.as_expr()),"right":str(b.as_expr()),"variable":str(u),"coefficients":[str(c) for c in coeff(p)],"determinant_evaluations":n};break
                    if found is not None:break
            assert found is not None,(ranks,"equality not excluded")
            record.update(status="equality",certificate=found)
        else:
            assert pivot in E
            assert audit.sgn(P2(S.Poly(pivot.as_expr(),y).nth(2))) in (-1,1)
            rep={};fix=ints.copy()
            for (_,ks),p,k in zip(groups,L,ranks):
                rep.setdefault(k,p)
                for j in ks:fix[j]=(k,k)
            g=[];steps=[]
            for q in witness[ranks]:
                ra=[range(fix[audit.ck(i,j)][0],fix[audit.ck(i,j)][1]+1) for i,j in combinations(q,2)]
                assert prod(map(len,ra))==1
                rr=tuple(v.start for v in ra);assert all(v in rep for v in rr)
                a,b,c,e,f,h=(rep[v] for v in rr)
                u,v,w0=a+b-e,a+c-f,b+c-h
                h0=8*a*b*c+2*u*v*w0-2*a*w0*w0-2*b*v*v-2*c*u*u
                assert h0==audit.determinant(tuple(rep[v] for v in rr))
                proj,n=projected(pivot,h0,y,x);assert not proj.is_zero
                g=gcd(g,coeff(proj))
                steps.append({"quartet":q,"rank_tuple":rr,"resultant_coefficients":[str(c) for c in coeff(proj)],"gcd":[str(c) for c in g],"determinant_evaluations":n})
            assert g and roots(S.Poly.from_list(g[::-1],x,domain=S.QQ),x)==0
            record.update(status="gram",pivot=str(pivot.as_expr()),steps=steps)
        counts[record["status"]]+=1;ledger.append(record);print(json.dumps(record),flush=True)
        (OUT/"cp42-ledger.json").write_bytes(dump(ledger))
        if len(ledger)%4==0:heartbeat()
    assert len(ledger)==prod(map(len,ranges))==12 and counts=={"sign":4,"equality":3,"gram":5}
    assert {tuple(a["ranks"]) for a in ledger if a["status"]=="gram"}==set(witness)
    check_ours()
    d=R+"resume_20261207/"+RUN+"/"
    evidence={"checkpoint":42,"parent":PARENT,"run_id":RUN,"target":"JSP-000899","formal_target":"Erdos1082.erdos_1082.parts.i","scope":"n=18 exactly 13 diameter endpoints; single previously interrupted CP41 binary (2,5,6) word; inherited geometric prerequisites","prior_exclusions_not_recredited":True,"new_words_excluded_conditionally":1,"new_assignments_excluded_conditionally":12,"counts":dict(counts),"new_complete_blocks":[],"conditional_frontier_if_prior_integrated":81,"full_eighteen_site_case_solved":False,"full_target_lean_checked":False,"whole_problem_solved":False,"partial_lean_sources_checked":13,"submitted":False,"prior_results_blob":prior_blob,"report":"TWO-FIVE-SIX-LAST-INTERRUPTED-WORD-42.md","results_path":d+"cp42-ledger.json","source_path":d+"guarded_research.py"}
    report="""# W05 checkpoint 42: last CP41 interrupted binary word

Exact JSP-000899 / Erdős 1082(i). The previous CP41 timeout for J=(0,1,4), mask=19, word 0110100110220 is now conditionally excluded. We reconstruct the 26 internal squared distances by both rooted coordinates and unique paths, enumerate all 12 internal rank assignments and exclude four by strict sign, three by polynomial equalities and five by planar Gram constraints. The latter use singleton rank quartets and a common quadratic pivot, direct bivariate resultants checked by exact Sylvester determinant interpolation, rational polynomial gcd and open-interval Sturm root counts. The determinant is also independently checked against permutation expansion. The inherited rank and angular bounds remain prerequisites; no earlier completed word is recredited. No complete graph block is claimed, no smaller endpoint case is resolved, and the original theorem remains open. No new Lean or official target check or external filing.

Next: independently integrate the local ternary results and remaining binary assignments under fresh ownership; do not count partial words or conditional forest totals as full original solutions.
"""
    state=json.loads(file(PARENT,W+"STATE.json")[0]);state["updated_at"]=now();state["status"]="paused_checkpointed";state["active_run"]=RUN
    state["evidence"]["checkpoint42"]=evidence;state["checkpoint"]=R+evidence["report"]
    state["research_status"]="Checkpoint 42: final CP41 interrupted word conditionally excluded; original target open."
    state["next_action"]="Audit remaining CP40 binary assignments and integrate independently verified ternary certificates; exact n=18 and global target open."
    (OUT/"CHECKPOINT-42.json").write_bytes(dump(evidence));(OUT/"report.md").write_text(report)
    assert head(WB)==PARENT
    files={R+"CHECKPOINT-42.json":dump(evidence),R+evidence["report"]:report.encode(),W+"STATE.json":dump(state),d+"cp42-ledger.json":(OUT/"cp42-ledger.json").read_bytes(),d+"guarded_research.py":pathlib.Path(__file__).read_bytes(),d+"coordination-receipt-before-release.json":(OUT/"coordination-receipt.json").read_bytes()}
    check_ours();c=create_commit(WB,PARENT,files,"W05 checkpoint 42: exact final interrupted binary word exclusion")
    if c is None:raise RuntimeError("W05 checkpoint CAS rejected; preserve artifact")
    log("research_checkpoint",commit=c,words=1,excluded=1)
    return {"commit":c,"path":R+"CHECKPOINT-42.json"}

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
