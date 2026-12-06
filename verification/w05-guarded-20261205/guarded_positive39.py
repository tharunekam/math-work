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
PARENT="41be98a6ac829e7cb4342a6d739a8cb048edb874"
OLD="b39d2799ee069ba4cb43ed364701fef876e4dddb"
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
    assert o["type"]=="file" and o["path"]==path
    if o["encoding"]!="base64":
        g=api("git/blobs/"+o["sha"]);assert g["encoding"]=="base64" and g["sha"]==o["sha"]
        b=base64.b64decode(g["content"])
    else:b=base64.b64decode(o["content"])
    assert blob(b)==o["sha"]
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
            if head(FL)!=f[0]:continue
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

from itertools import product
from math import prod,lcm,gcd
from collections import defaultdict
import sympy as S

def constraints(row,ranks):
    J,K,w,r=tuple(row["J"]),row["mask"],row["word"],row["ranks"]
    d=audit.coordinate_lengths(J,K,w);assert path_lengths(J,K,w)==d
    gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    groups=list(gs.items())
    A=tuple(max(abs(h[i]) for f,_ in groups for h,c in f) for i in range(2))
    L=[sum((c*audit.num(h,A) for h,c in f),audit.Z) for f,_ in groups]
    assert len(L)==len(ranks)
    fix={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    rep={}
    for (_,ks),p,rank in zip(groups,L,ranks):
        for k in ks:
            assert fix[k][0]<=rank<=fix[k][1]
            fix[k]=(rank,rank)
        rep.setdefault(rank,p)
    C=[]
    for i,p in enumerate(L):
        for j,q in enumerate(L[:i]):
            a,b=ranks[i],ranks[j]
            C.append(("rank",[(p-q if a>=b else q-p,"eq" if a==b else "gt")]))
    for size in (3,4):
        for q in combinations(range(13),size):
            rr=[range(fix[k][0],fix[k][1]+1) for k in (audit.ck(a,b) for a,b in combinations(q,2))]
            if any(any(a not in rep for a in ra) for ra in rr) or prod(map(len,rr))>24:continue
            opts=set()
            for rs in product(*rr):
                L0=tuple(rep[a] for a in rs)
                if size==3:
                    a,b,c=L0;opts.add((2*(a*b+a*c+b*c)-a*a-b*b-c*c,"gt"))
                else:opts.add((audit.determinant(L0),"eq"))
            C.append(("triangle" if size==3 else "gram",list(opts)))
    return C

def transform(p,chart):
    h=S.Rational(3,5) if chart==0 else S.Rational(1,4)
    terms=defaultdict(lambda:S.Integer(0))
    for (i,j),c in p.terms():terms[(i if chart==0 else j,i+j)]+=c*h**(i+j)
    terms={k:v for k,v in terms.items() if v}
    if not terms:return ()
    # Ratio variables t,u strictly positive; common monomial is nonzero.
    a=min(k[0] for k in terms);b=min(k[1] for k in terms)
    D=lcm(*(int(c.q) for c in terms.values()))
    z=tuple(sorted((i-a,j-b,int(c*D)) for (i,j),c in terms.items()))
    g=gcd(*(abs(c) for i,j,c in z))
    return tuple((i,j,c//g) for i,j,c in z)

def bound(p,box):
    # Exact integer enclosure over closed dyadic box, common positive scale.
    if not p:return 0,0
    a,b,d=box;m=max(i for i,j,c in p);n=max(j for i,j,c in p)
    l=[a**i*d**(m-i) for i in range(m+1)];h=[(a+1)**i*d**(m-i) for i in range(m+1)]
    v=[b**j*d**(n-j) for j in range(n+1)];w=[(b+1)**j*d**(n-j) for j in range(n+1)]
    lo=hi=0
    for i,j,c in p:
        z=c*l[i]*v[j];q=c*h[i]*w[j];lo+=min(z,q);hi+=max(z,q)
    return lo,hi

def fails(p,mode,box):
    if not p:return mode=="gt"
    if mode=="eq" and (all(c>0 for i,j,c in p) or all(c<0 for i,j,c in p)):return True
    lo,hi=bound(p,box)
    return hi<=0 if mode=="gt" else lo>0 or hi<0

def screen(C,chart,deadline):
    # chart0: y=3u/5, x=ty; chart1: x=u/4, y=tx; t=1 included.
    if chart==0:C=C+[("angle",[(audit.P(S.Rational(1,4)-audit.x),"gt")])]
    seen=set();conditions=[]
    for label,options in C:
        opts=tuple(sorted(set((transform(p,chart),mode) for p,mode in options)))
        if opts in seen or any(not p and mode=="eq" for p,mode in opts):continue
        seen.add(opts);conditions.append((label,opts))
    conditions.sort(key=lambda e:(len(e[1]),sum(len(p) for p,m in e[1]),e[0]))
    queue=deque([(0,0,1)]);counts=Counter();unresolved=[];tested=0
    while queue:
        if time.monotonic()>deadline or tested>=16000:
            unresolved+=list(queue);break
        box=queue.popleft();tested+=1
        for label,opts in conditions:
            if all(fails(p,m,box) for p,m in opts):
                counts[label]+=1;break
        else:
            a,b,d=box
            if d>=2**16:unresolved.append(box);continue
            queue.extend((2*a+i,2*b+j,2*d) for i,j in product(range(2),repeat=2))
    return {"chart":chart,"tested":tested,"excluded_leaves":dict(counts),"unresolved_count":len(unresolved),"unresolved_boxes":unresolved,"complete":not unresolved}

def residual_child(q,row,ranks):
    try:
        C=constraints(row,ranks)
        charts=[screen(C,i,time.monotonic()+22) for i in range(2)]
        q.put({"charts":charts,"constraint_count":len(C),"path_crosscheck":True,"excluded":all(z["complete"] for z in charts)})
    except BaseException:q.put({"error":traceback.format_exc(),"excluded":False})

def residual(row,ranks):
    ctx=mp.get_context("fork");q=ctx.Queue();p=ctx.Process(target=residual_child,args=(q,row,ranks));p.start()
    try:
        z=q.get(timeout=65);p.join(5)
        if p.is_alive():p.terminate();p.join()
        z["process_exit_code"]=p.exitcode
        if p.exitcode!=0:z["excluded"]=False;z["error"]="nonzero child exit"
        return z
    except Exception:
        p.terminate();p.join();return {"timeout":True,"excluded":False,"process_exit_code":p.exitcode}


# New necessary triangle constraints even when some palette ranks are missing.
# Use lower bound for the largest side and upper bounds for the two smaller.
# Distances are squared and share the same positive denominator.
def missing_triangle_constraints(row,ranks):
    J,K,w,r=tuple(row["J"]),row["mask"],row["word"],row["ranks"]
    d=audit.coordinate_lengths(J,K,w);assert path_lengths(J,K,w)==d
    gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    groups=list(gs.items())
    A=tuple(max(abs(h[i]) for f,_ in groups for h,c in f) for i in range(2))
    L=[sum((c*audit.num(h,A) for h,c in f),audit.Z) for f,_ in groups]
    fix={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    rep={0:audit.Z}
    for (_,ks),p,rank in zip(groups,L,ranks):
        rep.setdefault(rank,p)
        for k in ks:fix[k]=(rank,rank)
    assert 8 in rep
    lo={i:rep[max(j for j in rep if j<=i)] for i in range(1,9)}
    hi={i:rep[min(j for j in rep if j>=i)] for i in range(1,9)}
    C=[];seen=set()
    for q in combinations(range(13),3):
        rr=[range(fix[k][0],fix[k][1]+1) for k in (audit.ck(a,b) for a,b in combinations(q,2))]
        if all(all(a in rep for a in ra) for ra in rr):continue
        # Every alternative is included, with duplicate sorted rank triples removed.
        triples={tuple(sorted(rs,reverse=True)) for rs in product(*rr)}
        opts=set()
        for a,b,c in triples:
            A0,B0,C0=lo[a],hi[b],hi[c]
            # A genuine strict triangle gives sqrt(A0)<sqrt(B0)+sqrt(C0).
            # This is equivalent to (B0+C0-A0>0) OR
            # (4 B0 C0-(A0-B0-C0)^2>0), for positive B0,C0
            # whenever A0>=B0+C0. The disjunction is necessary in all cases.
            opts.add((B0+C0-A0,"gt"))
            opts.add((4*B0*C0-(A0-B0-C0)**2,"gt"))
        k=frozenset(opts)
        if k in seen:continue
        seen.add(k)
        # Discard automatically satisfied disjunctions only when a positive
        # orthant sign has actually been certified.
        if any(p.total_degree()==0 and p.LC()>0 for p,m in opts):continue
        C.append(("missing_triangle",list(opts)))
    return C

def bernstein_coeffs(p,a,b,d):
    # Convert integer power basis on [a/d,(a+1)/d] x [b/d,(b+1)/d]
    # to exact tensor Bernstein coefficients with a common positive scale.
    # First translate and scale into the unit square; then multiply by
    # m! n! to avoid all fractions in the Bernstein conversion.
    from math import comb,factorial
    if not p:return (0,0)
    m=max(i for i,j,c in p);n=max(j for i,j,c in p)
    q=defaultdict(int)
    for i,j,c in p:
        z=c*d**(m+n-i-j)
        for k in range(i+1):
            for l in range(j+1):
                q[k,l]+=z*comb(i,k)*comb(j,l)*a**(i-k)*b**(j-l)
    f,g=factorial(m),factorial(n)
    B=[]
    for i in range(m+1):
        for j in range(n+1):
            B.append(sum(v*comb(i,k)*(f//comb(m,k))*comb(j,l)*(g//comb(n,l))
                         for (k,l),v in q.items() if k<=i and l<=j))
    return min(B),max(B)

# Retain exact original enclosure, add a stronger Bernstein hull selectively.
def improved_fails(p,mode,box):
    if fails(p,mode,box):return True
    if not p:return False
    # Use inexpensive Bernstein check only for sparse low-degree conditions.
    if len(p)>20 or max(i for i,j,c in p)+max(j for i,j,c in p)>12:return False
    lo,hi=bernstein_coeffs(p,*box)
    return hi<=0 if mode=="gt" else lo>0 or hi<0

def screen35(C,chart,deadline):
    if chart==0:C=C+[("angle",[(audit.P(S.Rational(1,4)-audit.x),"gt")])]
    seen=set();conditions=[]
    for label,options in C:
        opts=tuple(sorted(set((transform(p,chart),mode) for p,mode in options)))
        if opts in seen or any(not p and mode=="eq" for p,mode in opts):continue
        seen.add(opts);conditions.append((label,opts))
    conditions.sort(key=lambda e:(len(e[1]),sum(len(p) for p,m in e[1]),e[0]))
    queue=deque([(0,0,1)]);counts=Counter();unresolved=[];tested=0
    while queue:
        if time.monotonic()>deadline or tested>=40000:
            unresolved+=list(queue);break
        box=queue.popleft();tested+=1
        for label,opts in conditions:
            if all(improved_fails(p,m,box) for p,m in opts):
                counts[label]+=1;break
        else:
            a,b,d=box
            if d>=2**16:unresolved.append(box);continue
            queue.extend((2*a+i,2*b+j,2*d) for i,j in product(range(2),repeat=2))
    # Store full unresolved box set in a compact separate artifact if needed.
    # The exact ordered list is preserved compressed; no truncation.
    import gzip
    raw=json.dumps(unresolved,separators=(",",":")).encode()
    return {"chart":chart,"tested":tested,"excluded_leaves":dict(counts),
            "unresolved_count":len(unresolved),"unresolved_sha256":hashlib.sha256(raw).hexdigest(),
            "unresolved_gzip_base64":base64.b64encode(gzip.compress(raw,mtime=0)).decode(),
            "complete":not unresolved}
def residual35_child(q,row,ranks):
    try:
        C=constraints(row,ranks); M=missing_triangle_constraints(row,ranks)
        charts=[screen35(C+M,i,time.monotonic()+35) for i in range(2)]
        q.put({"charts":charts,"constraint_count":len(C),"new_missing_triangle_count":len(M),
               "path_crosscheck":True,"excluded":all(z["complete"] for z in charts)})
    except BaseException:q.put({"error":traceback.format_exc(),"excluded":False})
def residual35(row,ranks):
    ctx=mp.get_context("fork");q=ctx.Queue();p=ctx.Process(target=residual35_child,args=(q,row,ranks));p.start()
    try:
        z=q.get(timeout=100);p.join(5)
        if p.is_alive():p.terminate();p.join()
        z["process_exit_code"]=p.exitcode
        if p.exitcode!=0:z["excluded"]=False;z["error"]="nonzero child exit"
        return z
    except Exception:
        p.terminate();p.join();return {"timeout":True,"excluded":False,"process_exit_code":p.exitcode}


# Checkpoint 36: Euclidean Ptolemy bounds and strict convex diagonal sums.
# All rank bounds are monotone; no unknown palette value is substituted as equality.
def quad_constraints(row,ranks):
    J,K,w,r=tuple(row["J"]),row["mask"],row["word"],row["ranks"]
    d=audit.coordinate_lengths(J,K,w);assert path_lengths(J,K,w)==d
    gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    groups=list(gs.items())
    A=tuple(max(abs(h[i]) for f,_ in groups for h,c in f) for i in range(2))
    L=[sum((c*audit.num(h,A) for h,c in f),audit.Z) for f,_ in groups]
    fix={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    rep={0:audit.Z}
    for (_,ks),p,rank in zip(groups,L,ranks):
        rep.setdefault(rank,p)
        for k in ks:
            assert fix[k][0]<=rank<=fix[k][1]
            fix[k]=(rank,rank)
    assert 8 in rep
    lo={i:rep[max(j for j in rep if j<=i)] for i in range(1,9)}
    hi={i:rep[min(j for j in rep if j>=i)] for i in range(1,9)}
    out=[];seen=set()
    def add(label,opts):
        opts=frozenset(opts)
        if opts in seen:return
        seen.add(opts)
        if any(p.total_degree()==0 and (p.LC()>0 or (m=="ge" and p.is_zero)) for p,m in opts):return
        out.append((label,list(opts)))
    for a,b,c,e in combinations(range(13),4):
        pairings=(((a,b),(c,e)),((a,c),(b,e)),((a,e),(b,c)))
        bands=[tuple(fix[audit.ck(*k)] for k in p) for p in pairings]
        lower=[tuple(lo[i] for i,j in z) for z in bands]
        upper=[tuple(hi[j] for i,j in z) for z in bands]
        # For every pairing P, Euclidean Ptolemy says product(P) <= sum
        # of the two other products. Squared products have denominator D^2.
        for i in range(3):
            j,k=[z for z in range(3) if z!=i]
            A0=lower[i][0]*lower[i][1]; B=upper[j][0]*upper[j][1]; C=upper[k][0]*upper[k][1]
            S0=B+C-A0
            add("ptolemy",[(S0,"ge"),(4*B*C-S0*S0,"ge")])
        # The diameter endpoints are in strict convex cyclic order.
        # By intersection of the diagonals and strict triangle inequalities,
        # the sum of their lengths strictly exceeds either opposite-side sum.
        # If A+B<=C+D and AB<=CD then sqrt(A)+sqrt(B)<=sqrt(C)+sqrt(D).
        A0,B=upper[1]
        for j in (0,2):
            C,D=lower[j]
            add("convex_diagonal_sum",[(A0+B-C-D,"gt"),(A0*B-C*D,"gt")])
    return out

def fails36(p,mode,box):
    if mode!="ge":return improved_fails(p,mode,box)
    if not p:return False
    if all(c<0 for i,j,c in p):return True # strictly positive t,u
    lo,hi=bound(p,box)
    if hi<0:return True
    if len(p)<=20 and max(i for i,j,c in p)+max(j for i,j,c in p)<=12:
        return bernstein_coeffs(p,*box)[1]<0
    return False

def screen36(C,chart,deadline):
    if chart==0:C=C+[("angle",[(audit.P(S.Rational(1,4)-audit.x),"gt")])]
    conditions=[];seen=set()
    for label,options in C:
        opts=tuple(sorted(set((transform(p,chart),mode) for p,mode in options)))
        if opts in seen or any(not p and mode in ("eq","ge") for p,mode in opts):continue
        seen.add(opts);conditions.append((label,opts))
    conditions.sort(key=lambda e:(len(e[1]),sum(len(p) for p,m in e[1]),e[0]))
    queue=deque([(0,0,1)]);counts=Counter();unresolved=[];tested=0
    while queue:
        if time.monotonic()>deadline or tested>=40000:
            unresolved+=list(queue);break
        box=queue.popleft();tested+=1
        for label,opts in conditions:
            if all(fails36(p,m,box) for p,m in opts):
                counts[label]+=1;break
        else:
            a,b,d=box
            if d>=2**16:unresolved.append(box);continue
            queue.extend((2*a+i,2*b+j,2*d) for i,j in product(range(2),repeat=2))
    import gzip
    raw=json.dumps(unresolved,separators=(",",":")).encode()
    return {"chart":chart,"tested":tested,"excluded_leaves":dict(counts),
            "unresolved_count":len(unresolved),"unresolved_sha256":hashlib.sha256(raw).hexdigest(),
            "unresolved_gzip_base64":base64.b64encode(gzip.compress(raw,mtime=0)).decode(),
            "complete":not unresolved}

def child36(q,row,ranks):
    try:
        Q=quad_constraints(row,ranks); C=constraints(row,ranks)+missing_triangle_constraints(row,ranks)+Q
        z=[screen36(C,i,time.monotonic()+35) for i in range(2)]
        q.put({"charts":z,"new_quad_constraints":dict(Counter(k for k,v in Q)),
               "path_crosscheck":True,"excluded":all(c["complete"] for c in z)})
    except BaseException:q.put({"error":traceback.format_exc(),"excluded":False})

def guarded_child(target,args,timeout):
    ctx=mp.get_context("fork");q=ctx.Queue();p=ctx.Process(target=target,args=(q,*args));p.start()
    try:
        z=q.get(timeout=timeout);p.join(8)
        if p.is_alive():p.terminate();p.join()
        z["process_exit_code"]=p.exitcode
        if p.exitcode!=0:
            z["excluded"]=False;z["error"]="nonzero child exit"
        return z
    except Exception:
        p.terminate();p.join();return {"timeout":True,"excluded":False,"process_exit_code":p.exitcode}


# Checkpoint 37: squared Euclidean distance matrices are conditionally
# negative semidefinite. For integer weights summing to zero,
# -sum_{i<j} w_i w_j d_ij^2 = ||sum_i w_i P_i||^2 >= 0.
# Each term is replaced in the direction of an upper bound using rank bands.
def energy_constraints(row,ranks):
    J,K,w,r=tuple(row["J"]),row["mask"],row["word"],row["ranks"]
    d=audit.coordinate_lengths(J,K,w);assert path_lengths(J,K,w)==d
    gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    groups=list(gs.items())
    A=tuple(max(abs(h[i]) for f,_ in groups for h,c in f) for i in range(2))
    L=[sum((c*audit.num(h,A) for h,c in f),audit.Z) for f,_ in groups]
    fix={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    rep={0:audit.Z}
    assert len(L)==len(ranks)
    for (_,ks),p,rank in zip(groups,L,ranks):
        rep.setdefault(rank,p)
        for k in ks:
            assert fix[k][0]<=rank<=fix[k][1]
            fix[k]=(rank,rank)
    assert 8 in rep
    lo={i:max(j for j in rep if j<=i) for i in range(1,9)}
    hi={i:min(j for j in rep if j>=i) for i in range(1,9)}
    bands={(a,b):(lo[fix[audit.ck(a,b)][0]],hi[fix[audit.ck(a,b)][1]]) for a,b in combinations(range(13),2)}
    signatures=set(); counts=Counter()
    def add(q,weights):
        assert sum(weights)==0
        v=[0]*9
        for i,j in combinations(range(len(q)),2):
            c=-weights[i]*weights[j]
            low,high=bands[q[i],q[j]]
            v[high if c>0 else low]+=c
        assert sum(v)==sum(x*x for x in weights)//2
        # If all suffix sums are nonnegative, the expression is
        # automatically nonnegative on increasing positive ranks.
        if all(sum(v[i:])>=0 for i in range(1,9)):return
        v[0]=0 # rank zero contributes exactly zero
        g=gcd(*(abs(x) for x in v))
        if not g:return
        key=tuple(x//g for x in v)
        if key not in signatures:
            signatures.add(key);counts[len(q)]+=1
    for size in (4,5,6):
        for q in combinations(range(13),size):
            if size==5:
                for i in range(5):
                    for j in range(5):
                        if i!=j:add(q,[2 if k==i else 1 if k==j else -1 for k in range(5)])
            else:
                for pos in combinations(range(1,size),size//2-1):
                    pos=set(pos)|{0}
                    add(q,[1 if k in pos else -1 for k in range(size)])
    polys=set()
    for v in sorted(signatures):
        p=sum((v[i]*rep[i] for i in rep if v[i]),audit.Z)
        if not p.is_zero:polys.add(p)
    return [("squared_distance_energy",[(p,"ge")]) for p in sorted(polys,key=lambda p:tuple(p.terms()))],dict(counts)

def screen37(C,chart,old,deadline):
    import gzip
    from fractions import Fraction
    raw=gzip.decompress(base64.b64decode(old["unresolved_gzip_base64"]))
    assert hashlib.sha256(raw).hexdigest()==old["unresolved_sha256"]
    roots=[tuple(z) for z in json.loads(raw)]
    assert len(roots)==old["unresolved_count"] and len(set(roots))==len(roots)
    for a,b,d in roots:assert 0<=a<d and 0<=b<d and d>0 and d&(d-1)==0
    # The earlier screen partitions [0,1]^2 dyadically; verify no
    # positive-area overlap in inherited unresolved boxes by ancestor checks.
    rootset=set(roots)
    for a,b,d in roots:
        while d>1:
            a,b,d=a//2,b//2,d//2
            assert (a,b,d) not in rootset
    if chart==0:C=C+[("angle",[(audit.P(S.Rational(1,4)-audit.x),"gt")])]
    conditions=[];seen=set()
    for label,options in C:
        opts=tuple(sorted(set((transform(p,chart),mode) for p,mode in options)))
        if opts in seen or any(not p and mode in ("eq","ge") for p,mode in opts):continue
        seen.add(opts);conditions.append((label,opts))
    # Cheap exact monomial bounds first, new energy conditions before
    # more costly disjunctive geometry; no approximate exclusions.
    conditions.sort(key=lambda e:(len(e[1]),sum(len(p) for p,m in e[1]),e[0]))
    queue=deque(roots);counts=Counter();unresolved=[];tested=0;witness=[]
    while queue:
        if time.monotonic()>deadline or tested>=100000:
            unresolved+=list(queue);break
        box=queue.popleft();tested+=1
        for k,(label,opts) in enumerate(conditions):
            if all(fails36(p,m,box) for p,m in opts):
                counts[label]+=1;witness.append((*box,k));break
        else:
            a,b,d=box
            if d>=2**20:unresolved.append(box);continue
            queue.extend((2*a+i,2*b+j,2*d) for i,j in product(range(2),repeat=2))
    # Exact area accounting of newly partitioned inherited boxes.
    def area(boxes):return sum((Fraction(1,z[2]**2) for z in boxes),Fraction())
    assert area(roots)==area(unresolved)+area(witness)
    def pack(z):
        raw=json.dumps(z,separators=(",",":")).encode()
        return hashlib.sha256(raw).hexdigest(),base64.b64encode(gzip.compress(raw,mtime=0)).decode()
    uh,ub=pack(unresolved);wh,wb=pack(witness);ch,cb=pack(conditions)
    # Preserve exact transformed constraints and rejecting condition index per
    # new leaf so an independent checker can replay without time dependence.
    return {"chart":chart,"inherited_boxes":len(roots),"tested":tested,
            "excluded_leaves":dict(counts),"unresolved_count":len(unresolved),
            "unresolved_sha256":uh,"unresolved_gzip_base64":ub,
            "witness_count":len(witness),"witness_sha256":wh,"witness_gzip_base64":wb,
            "conditions_sha256":ch,"conditions_gzip_base64":cb,
            "area_conserved":True,"complete":not unresolved}

def child37(q,row,old):
    try:
        ranks=old["ranks"]
        E,n=energy_constraints(row,ranks)
        C=constraints(row,ranks)+missing_triangle_constraints(row,ranks)+quad_constraints(row,ranks)+E
        z=[screen37(C,i,old["charts"][i],time.monotonic()+85) for i in range(2)]
        q.put({"charts":z,"energy_signatures_by_support":n,"energy_polynomials":len(E),
               "path_crosscheck":True,"excluded":all(c["complete"] for c in z)})
    except BaseException:q.put({"error":traceback.format_exc(),"excluded":False})

# Checkpoint 38: exact six-anchor elimination of two missing squared ranks.
# Scaling all squared distances by a common positive denominator preserves
# every identity below. No division by a pivot is required.
X=S.Symbol("x")
UP=lambda z:S.Poly(z,X,domain=S.QQ)
UZ=UP(0); UO=UP(1)
def add3(a,b):return tuple(x+y for x,y in zip(a,b))
def sub3(a,b):return tuple(x-y for x,y in zip(a,b))
def scale3(a,s):return tuple(x*s for x in a)
def const3(a):return (UZ,UZ,a)
def linear_forms(D,dp):
    a=D(0,1); c=D(0,2); b=a+c-D(1,2)
    H00=2*a; H11=2*c; det=H00*H11-b*b
    wp=[sub3(add3(const3(D(0,k)),dp[0]),dp[k]) for k in (1,2)]
    eq=[]
    for k in range(3,6):
        j0=D(0,1)+D(0,k)-D(1,k);j1=D(0,2)+D(0,k)-D(2,k)
        lhs=scale3(sub3(add3(const3(D(0,k)),dp[0]),dp[k]),det)
        rhs=add3(scale3(wp[0],H11*j0-b*j1),scale3(wp[1],H00*j1-b*j0))
        eq.append(sub3(lhs,rhs))
    return eq,wp,det,H00,H11,b
def elimination(D,dp):
    eq,wp,det,H00,H11,b=linear_forms(D,dp)
    polys=[]
    # A wholly constant linear equation is itself necessary.
    polys.extend(c for a,b,c in eq if a.is_zero and b.is_zero)
    for i,j in combinations(range(3),2):
        ai,bi,ci=eq[i];aj,bj,cj=eq[j]
        delta=ai*bj-aj*bi;nu=bi*cj-bj*ci;nv=ci*aj-cj*ai
        k=3-i-j;ak,bk,ck=eq[k]
        polys.append(ak*nu+bk*nv+ck*delta)
        if delta.is_zero:continue
        def num(t):return t[0]*nu+t[1]*nv+t[2]*delta
        w0,w1=map(num,wp)
        polys.append(2*det*num(dp[0])*delta-H11*w0*w0+2*b*w0*w1-H00*w1*w1)
    return [p for p in polys if not p.is_zero]
def algebra_selftest():
    pts=[(S.Integer(k),S.Integer(k*k)) for k in range(6)]
    q=(X,X*X)
    dist=lambda a,b:UP((a[0]-b[0])**2+(a[1]-b[1])**2)
    D=lambda i,j:dist(pts[i],pts[j]); ds=[dist(p,q) for p in pts]
    for i,j in combinations(range(6),2):
        dp=[(UO,UZ,UZ) if k==i else (UZ,UO,UZ) if k==j else const3(d) for k,d in enumerate(ds)]
        assert not elimination(D,dp), (i,j)
    dp=[(UO,UZ,UZ),(UZ,UO,UZ)]+[const3(d) for d in ds[2:]]
    dp[5]=const3(ds[5]+UO)
    assert elimination(D,dp)
    return {"true_parameterized_examples":15,"perturbed_obstruction":True}
def coeff(p):return [str(c) for c in p.all_coeffs()]
def strip_boundary(g):
    if g.is_zero:return g
    for f,r in [(UP(X),0),(UP(4*X-1),S.Rational(1,4))]:
        while g.degree()>0 and g.eval(r)==0:g=g.exquo(f)
    return g.monic()
def nroots(g):
    if g.is_zero:return None
    if g.degree()==0:return 0
    return int(g.count_roots(0,S.Rational(1,4)))
def tuple_certificate(D,dp):
    polys=elimination(D,dp)
    g=UZ
    for p in polys:g=S.gcd(g,p)
    g=strip_boundary(g)
    return g,{"polynomials":[coeff(p) for p in polys],"gcd_open_interval":coeff(g),"root_count":nroots(g)}
def anchor_research(row,ranks):
    J,K,w,r=tuple(row["J"]),row["mask"],row["word"],row["ranks"]
    d=audit.coordinate_lengths(J,K,w);assert path_lengths(J,K,w)==d
    assert set(w)-{"0"}=={"1"}
    gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    groups=list(gs.items())
    A=tuple(max(abs(h[i]) for f,_ in groups for h,c in f) for i in range(2))
    assert A[1]==0
    L=[sum((c*audit.num(h,A) for h,c in f),audit.Z) for f,_ in groups]
    assert len(L)==len(ranks)
    fix={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    rep={};pairs={}
    for (_,ks),p,rank in zip(groups,L,ranks):
        expr=p.as_expr()
        assert expr.free_symbols<= {audit.x}
        p=UP(expr.subs(audit.x,X))
        rep.setdefault(rank,p)
        for k in ks:
            assert fix[k][0]<=rank<=fix[k][1]
            fix[k]=(rank,rank);pairs[k]=p
    assert len(rep)==6 and 8 in rep
    missing=sorted(set(range(1,9))-set(rep));assert len(missing)==2
    ck=lambda a,b:audit.ck(min(a,b),max(a,b))
    components=set()
    for a in range(13):
        components.add(tuple(b for b in range(13) if a==b or ck(a,b) in pairs))
    assert sorted(map(len,components))==[2,5,6]
    anchors=next(c for c in components if len(c)==6)
    D=lambda i,j:pairs[ck(anchors[i],anchors[j])]
    # All ordered distances here are symmetric. No-three-collinear guarantees
    # the first three anchors are affinely independent in a genuine realization.
    palette={k:const3(v) for k,v in rep.items()}
    palette[missing[0]]=(UO,UZ,UZ);palette[missing[1]]=(UZ,UO,UZ)
    opts={p:[list(range(fix[ck(a,p)][0],fix[ck(a,p)][1]+1)) for a in anchors] for p in range(13) if p not in anchors}
    rows=[];common=UZ;excluded=False
    for p,rr in sorted(opts.items(),key=lambda e:(prod(map(len,e[1])),e[0])):
        total=prod(map(len,rr))
        if total>256:
            rows.append({"pin":p,"candidate_count":total,"skipped":True});continue
        entries=[];union=UO;unrestricted=False
        for tup in product(*rr):
            g,cert=tuple_certificate(D,[palette[k] for k in tup])
            entries.append({"ranks":tup,**cert})
            if g.is_zero:unrestricted=True
            elif cert["root_count"]:
                # If a previous pin restricts x, only common factors matter.
                h=g if common.is_zero else S.gcd(common,g)
                union=S.lcm(union,h).monic()
        assert len(entries)==total
        if not unrestricted:
            common=strip_boundary(union if common.is_zero else S.gcd(common,union))
        roots=nroots(common)
        rows.append({"pin":p,"candidate_count":total,"entries":entries,
                     "unrestricted_tuple_present":unrestricted,"common_polynomial":coeff(common),
                     "common_root_count":roots})
        if roots==0:
            excluded=True;break
    return {"excluded":excluded,"anchors":anchors,"missing_ranks":missing,"denominator_power":A,
            "represented_polynomials":{str(k):coeff(v) for k,v in rep.items()},
            "pins":rows,"final_common_polynomial":coeff(common),"final_root_count":nroots(common)}
def anchor_child(q,row,ranks):
    try:q.put(anchor_research(row,ranks))
    except BaseException:q.put({"error":traceback.format_exc(),"excluded":False})

# CP39 independent extension: complete zero/one/two missing-rank
# equations and remove the upper-angle hypothesis for these four assignments.
from fractions import Fraction as F
def trim(a):
    while a and not a[-1]: a.pop()
    return a
def frac_poly(p): return trim([F(str(c)) for c in reversed(p.all_coeffs())])
def rem(a,b):
    a=a[:]
    while a and len(a)>=len(b):
        k=len(a)-len(b);q=a[-1]/b[-1]
        for j,c in enumerate(b):a[j+k]-=q*c
        trim(a)
    return a
def fgcd(a,b):
    while b:a,b=b,rem(a,b)
    return [v/a[-1] for v in a] if a else []
def vari(v):
    s=[1 if x>0 else -1 for x in v if x]
    return sum(a!=b for a,b in zip(s,s[1:]))
def positive_roots(g):
    if g.is_zero:return None
    while g.degree()>0 and g.eval(0)==0:g=g.exquo(UP(X))
    g=g.sqf_part();a=frac_poly(g);b=trim([i*a[i] for i in range(1,len(a))]);seq=[a]
    while b:
        seq.append(b);a,b=b,[-v for v in rem(a,b)]
    count=vari([a[0] for a in seq])-vari([a[-1] for a in seq])
    assert count==int(g.count_roots(0,S.oo))
    return count
def complete_elimination(D,dp,n):
    eq,wp,det,H00,H11,b=linear_forms(D,dp)
    polys=[c for a,b0,c in eq if a.is_zero and b0.is_zero]
    def norm(delta,nu,nv):
        def num(t):return t[0]*nu+t[1]*nv+t[2]*delta
        w0,w1=map(num,wp)
        return 2*det*num(dp[0])*delta-H11*w0*w0+2*b*w0*w1-H00*w1*w1
    if n==0:polys.append(norm(UO,UZ,UZ))
    elif n==1:
        for ai,bi,ci in eq:
            assert bi.is_zero
            for aj,bj,cj in eq:polys.append(ai*cj-aj*ci)
            polys.append(norm(ai,-ci,UZ))
    else:
        assert n==2
        for i,j in combinations(range(3),2):
            ai,bi,ci=eq[i];aj,bj,cj=eq[j]
            delta=ai*bj-aj*bi;nu=bi*cj-bj*ci;nv=ci*aj-cj*ai
            ak,bk,ck=eq[3-i-j]
            polys.extend([ak*nu+bk*nv+ck*delta,norm(delta,nu,nv)])
    return [p for p in polys if not p.is_zero]
def selftest39():
    pts=[(S.Integer(k),S.Integer(k*k)) for k in range(6)]
    q=(X,X*X);dist=lambda a,b:UP((a[0]-b[0])**2+(a[1]-b[1])**2)
    D=lambda i,j:dist(pts[i],pts[j]);ds=[dist(p,q) for p in pts]
    count=0
    for n in range(3):
        for inds in combinations(range(6),n):
            dp=[(UO,UZ,UZ) if inds and k==inds[0] else (UZ,UO,UZ) if n==2 and k==inds[1] else const3(d) for k,d in enumerate(ds)]
            assert not complete_elimination(D,dp,n);count+=1
    assert positive_roots(UP(X*(X-1)*(X+1)*(X-2)**2))==2
    return {"valid_parametric_cases":count,"positive_sturm_selftest":True}
def audit39(row,ranks):
    J,K,w,r=tuple(row["J"]),row["mask"],row["word"],row["ranks"]
    d=audit.coordinate_lengths(J,K,w);assert path_lengths(J,K,w)==d
    assert set(w)-{"0"}=={"1"}
    gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    A=tuple(max(abs(h[i]) for f in gs for h,c in f) for i in range(2));assert A[1]==0
    L=[sum((c*audit.num(h,A) for h,c in f),audit.Z) for f in gs];assert len(L)==len(ranks)==6
    fix={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    rep={};pairs={}
    for ks,p,rank in zip(gs.values(),L,ranks):
        expr=p.as_expr();assert expr.free_symbols<={audit.x}
        p=UP(expr.subs(audit.x,X));rep[rank]=p
        for k in ks:
            assert fix[k][0]<=rank<=fix[k][1]
            fix[k]=(rank,rank);pairs[k]=p
    assert len(rep)==6 and 8 in rep and 7 in rep and not rep[7].is_zero
    missing=sorted(set(range(1,9))-set(rep));assert len(missing)==2
    ck=lambda a,b:audit.ck(min(a,b),max(a,b))
    components={tuple(b for b in range(13) if a==b or ck(a,b) in pairs) for a in range(13)}
    assert sorted(map(len,components))==[2,5,6]
    anchors=next(c for c in components if len(c)==6)
    D=lambda i,j:pairs[ck(anchors[i],anchors[j])]
    pin={1027:0,19:4}[K];assert pin not in anchors
    rr=[range(fix[ck(a,pin)][0],fix[ck(a,pin)][1]+1) for a in anchors];assert prod(map(len,rr))==96
    entries=[]
    for tup in product(*rr):
        used=sorted(set(tup)&set(missing));palette={k:const3(p) for k,p in rep.items()}
        for i,k in enumerate(used):palette[k]=(UO,UZ,UZ) if i==0 else (UZ,UO,UZ)
        ps=complete_elimination(D,[palette[k] for k in tup],len(used))
        g=UZ;fg=[]
        for p in ps:g=g.gcd(p);fg=fgcd(fg,frac_poly(p))
        if not g.is_zero:g=g.monic()
        assert fg==frac_poly(g)
        before=positive_roots(g);after=g;removed=[]
        if not after.is_zero:
            # A positive distance rank cannot vanish. Factors shared with
            # its polynomial may be removed, including all multiplicities.
            while after.degree()>0:
                h=after.gcd(rep[7])
                if h.degree()<=0:break
                removed.append(coeff(h));after=after.exquo(h)
        count=positive_roots(after)
        entries.append({"tuple":tup,"missing_used":len(used),"polynomials":[coeff(p) for p in ps],
                        "gcd":coeff(g),"positive_roots_before":before,"rank7_zero_factors":removed,
                        "remaining_polynomial":coeff(after),"remaining_positive_roots":count,"independent_gcd_and_sturm":True})
    assert len(entries)==96
    return {"pin":pin,"anchors":anchors,"missing_ranks":missing,"rank_bands":[list(a) for a in rr],"represented":{str(k):coeff(p) for k,p in rep.items()},
            "entries":entries,"no_positive_root":sum(e["positive_roots_before"]==0 for e in entries),
            "rank7_zero_rejections":sum(e["positive_roots_before"]!=0 and e["remaining_positive_roots"]==0 for e in entries),
            "excluded":all(e["remaining_positive_roots"]==0 for e in entries)}
def child39(q,row,ranks):
    try:q.put(audit39(row,ranks))
    except BaseException:q.put({"error":traceback.format_exc(),"excluded":False})
def research():
    check_ours()
    global audit
    audit=load_module("audit_256",OLD,P+"audit_256.py")
    test=selftest39();log("algebra_selftest",**test)
    old38=json.loads(file(PARENT,R+"CHECKPOINT-38.json")[0]);assert old38["assignments_unresolved"]==4
    prior=json.loads(file(PARENT,old38["results_path"])[0]);assert len(prior)==4 and all(not z["excluded"] and z["process_exit_code"]==0 for z in prior)
    old33=json.loads(file(PARENT,R+"CHECKPOINT-33.json")[0])
    rows=json.loads(file(PARENT,old33["results_path"],"44420e402e03eee216aa0f13e2d1b5f87239852a")[0])
    key=lambda z:(tuple(z["J"]),z["mask"],z["word"])
    lookup={key(r):r for r in rows};results=[]
    for old in prior:
        heartbeat();row=lookup[key(old)];assert old["ranks"] in row["survivors"]
        z={k:old[k] for k in ("J","mask","word","ranks")}
        z.update(guarded_child(child39,(row,old["ranks"]),255));results.append(z)
        (OUT/"positive39-results.json").write_bytes(dump(results))
        log("positive_axis_assignment",**{k:v for k,v in z.items() if k!="entries"})
    check_ours()
    n=sum(z["excluded"] and z["process_exit_code"]==0 for z in results)
    count=sum(len(z.get("entries",[])) for z in results)
    zero=sum(z.get("no_positive_root",0) for z in results)
    rank7=sum(z.get("rank7_zero_rejections",0) for z in results)
    d=R+"resume_20261206/"+RUN+"/"
    evidence={"checkpoint":39,"parent":PARENT,"run_id":RUN,"target":"JSP-000899","formal_target":"Erdos1082.erdos_1082.parts.i",
              "scope":"n=18 exactly 13 diameter endpoints; four CP38 residual rank assignments; selected six-anchor pins, entire positive angular parameter axis",
              "assignments_attempted":4,"new_assignments_excluded_conditionally":n,"assignments_unresolved":4-n,"tuple_certificates":count,
              "no_positive_root":zero,"rank7_zero_rejections":rank7,"upper_angle_bound_used":False,
              "new_complete_blocks":[],"conditional_frontier_if_prior_integrated":81,"prior_exclusions_not_recredited":True,
              "full_eighteen_site_case_solved":False,"full_target_lean_checked":False,"partial_lean_sources_checked":13,
              "submitted":False,"whole_problem_solved":False,"selftest":test,"independent_geometric_provenance_pending":True,
              "results_path":d+"positive39-results.json","source_path":d+"guarded_research.py","report":"TWO-FIVE-SIX-POSITIVE-AXIS-39.md"}
    report=f"""# W05 checkpoint 39: positive-axis six-anchor certificates

Parent {PARENT}. All four CP38 residual rank assignments attempted; {n} conditionally excluded by {count} tuple certificates. {zero} tuples had no strictly positive real polynomial root, {rank7} were rejected because any positive root forces represented distance rank 7 to vanish. Independent rational polynomial Euclidean GCD and Sturm sign variations agree with the exact SymPy checks on every completed tuple. The inherited upper bound x<1/4 is not used here. This does not prove the validity/completeness of the historical rank enumeration or any earlier angular-domain exclusions.

For zero missing ranks use all constant consistency equations and the Gram norm equation directly. For one missing rank use all 2 by 2 consistency minors and the norm equation multiplied by the square of each coefficient pivot. For two missing ranks use the determinant identities and the homogenized norm equation as at CP38. All these identities hold without division at zero pivots; no exclusion is credited for an identically zero obstruction. The common positive distance scale preserves rank 7 positivity, so every factor shared with that rank polynomial may be stripped before counting positive real roots, with multiplicities. No other numerical approximation is involved.

A zero or nonzero child exit is distinguished in the evidence; only a clean exit and full 96-tuple coverage at the selected pin count. No graph block newly credited until historical words, geometric rank premises and earlier exclusions are independently integrated. The conditional 81-pattern frontier is unchanged; lower diameter-endpoint counts, full n=18, and general n remain open. No new Lean checks, submission, acceptance, or award.
"""
    state=json.loads(file(PARENT,W+"STATE.json")[0]);state["updated_at"]=now();state["status"]="paused_checkpointed";state["active_run"]=RUN
    state["evidence"]["checkpoint39"]=evidence;state["checkpoint"]=R+evidence["report"]
    state["research_status"]="Checkpoint 39: positive-axis six-anchor certificate extension; original target open."
    state["next_action"]="Review exact CP39 certificates and original rank/angle provenance; integrate all prior unary words and complete forest coverage; keep the same target."
    (OUT/"CHECKPOINT-39.json").write_bytes(dump(evidence));(OUT/"report.md").write_text(report)
    assert head(WB)==PARENT
    files={R+"CHECKPOINT-39.json":dump(evidence),R+evidence["report"]:report.encode(),W+"STATE.json":dump(state),d+"positive39-results.json":dump(results),
           d+"guarded_research.py":pathlib.Path(__file__).read_bytes(),d+"coordination-receipt-before-release.json":(OUT/"coordination-receipt.json").read_bytes()}
    check_ours();c=create_commit(WB,PARENT,files,"W05 checkpoint 39: positive-axis six-anchor certificate extension")
    if c is None:raise RuntimeError("W05 checkpoint CAS rejected; preserve artifact")
    log("research_checkpoint",commit=c,assignments_excluded=n)
    return {"commit":c,"path":R+"CHECKPOINT-39.json"}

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
