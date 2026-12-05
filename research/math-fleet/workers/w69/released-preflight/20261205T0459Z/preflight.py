"""Read-only destination preflight: canonical reduction closure, PRs, operations ownership and the public site."""
import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, io, json, os, pathlib, re, subprocess, time, urllib.error, urllib.parse as url, urllib.request as req
UP="lefttosolve2/open-math-agents"; FORK="tharunekam/open-math-agents"; WORK="tharunekam/math-work"
ID="Erdos1191.erdos_1191.parts.i"
DEST="proofs/"+ID+".lean"; NEED="reductions/"+ID.rsplit(".H1",1)[0]+".lean"
SITE="https://www.lefttosolve.com"
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
def sha(v):return hashlib.sha256(v).hexdigest()
def valid(blob):return isinstance(blob,str) and re.fullmatch("[0-9a-f]{40}",blob)
def error(ex):return str(ex)[:220]
def gh(route,raw=None):
    for attempt in range(3):
        cmd=["gh","api"]+([] if raw is None else ["-H","Accept: "+raw])+[route]
        p=subprocess.run(cmd,capture_output=True,timeout=55)
        if p.returncode==0:return p.stdout
        found=re.findall(rb"HTTP [1-5]\d\d",p.stderr)
        if attempt==2 or b"HTTP 404" in found:raise RuntimeError("GitHub "+(found[-1].decode() if found else "read error"))
        time.sleep(1)
def api(repo,path):return json.loads(gh("repos/"+repo+"/"+path))
def objectbytes(repo,blob):
    o=api(repo,"git/blobs/"+blob)
    raw=base64.b64decode(o["content"])
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==blob
    return raw
def read_state(branch,path):
    ref=api(WORK,"commits/"+url.quote(branch,safe=""))["sha"]
    file=api(WORK,"contents/"+path+"?ref="+ref); data=base64.b64decode(file["content"])
    return ref,file["sha"],json.loads(data)
def web(route):
    with req.urlopen(req.Request(SITE+route,headers={"User-Agent":"math-fleet-read-only-preflight/1","Accept":"application/json,text/html;q=0.7"}),timeout=40) as resp:
        raw=resp.read(25000000);return {"url":resp.url,"http":resp.status,"date":resp.headers.get("Date"),"bytes":len(raw),"sha256":sha(raw)},raw
def site_part():
    proofp=DEST
    q={"view":"earliest","paths":proofp}
    cases={"exact_target":"/api/problems/"+ID,"live_desk_board":"/api/desk/board?"+url.urlencode({"problem":ID}),"signed_queue_all_authors":"/api/queue?"+url.urlencode(q),"signed_queue_other_authors":"/api/queue?"+url.urlencode(dict(q,by="tharunekam")),"independent_pr_filing_order":"/api/pending?"+url.urlencode(dict(q,by="tharunekam")),"author_pr_snapshot":"/api/pending?handle=tharunekam","target_page":"/p/"+ID}
    def one(pair):
        name,route=pair
        try:
            meta,data=web(route)
            if name=="target_page":
                t=re.search(r"<title[^>]*>(.*?)</title>",data.decode(errors="replace"),re.I|re.S)
                meta["title"]=t.group(1) if t else None
            else:
                v=json.loads(data)
                if name=="author_pr_snapshot":
                    meta["keys"]=list(v);meta["asOf"]=v.get("asOf");meta["exact_matches"]=[]
                    def walk(x):
                        if isinstance(x,dict):
                            if any(isinstance(a,str) and (a==ID or a==DEST) for a in x.values()):meta["exact_matches"].append(x)
                            for a in x.values():walk(a)
                        elif isinstance(x,list):
                            for a in x:walk(a)
                    walk(v)
                else:meta["reply"]=v
            return name,meta
        except Exception as e:return name,{"gap":error(e)}
    with cf.ThreadPoolExecutor(max_workers=4) as pool:return dict(pool.map(one,cases.items()))
def receipts():
    # Public, append-only receipt log. Bind SHA-256 for every displayed line and detect missing sequences.
    out={"pages":[],"matches":[]};first=json.loads(web("/api/receipts?after=0&limit=1")[1]);n=int(first["head"]["seq"]);out["head_at_start"]=first["head"]
    def page(after):
        meta,raw=web("/api/receipts?"+url.urlencode({"after":after,"limit":1000}));v=json.loads(raw)
        rows=[r for r in v["receipts"] if r["seq"]<=n]
        expected=list(range(after+1,min(after+1000,n)+1))
        assert [r["seq"] for r in rows]==expected, "noncontiguous public receipt page"
        last=None;found=[];firstprev=None
        for r in rows:
            line=r["line"];h=sha(line.encode())
            assert h==r["entryHash"],"receipt canonical line hash mismatch"
            if last is not None:assert last in line,"public chain link missing"
            if firstprev is None:firstprev=line
            if ID in line:found.append(r)
            last=h
        return {"first":rows[0]["seq"],"last":rows[-1]["seq"],"last_hash":last,"http_body_sha256":meta["sha256"]},firstprev,found
    prev=None
    with cf.ThreadPoolExecutor(max_workers=3) as pool:
        for meta,line,found in pool.map(page,range(0,n,1000)):
            if prev:assert prev in line
            prev=meta["last_hash"];out["pages"].append(meta);out["matches"].extend(found)
    out["inspected_receipts"]=n;out["last_verified_entry_hash"]=prev
    return out
def canonical():
    main=api(UP,"commits/main"); base=main["sha"];root=api(UP,"git/trees/"+main["commit"]["tree"]["sha"]);assert not root["truncated"]
    out={"main":base,"directory_trees":{},"direct_path":None,"source_dependencies":{},"declared_reductions":{}}
    dirs={}
    for name in ["reductions","proofs","tools","problems","proposals"]:
        if not any(x["path"]==name for x in root["tree"]):continue
        b=next(x["sha"] for x in root["tree"] if x["path"]==name);tree=api(UP,"git/trees/"+b);assert not tree["truncated"]
        dirs[name]={x["path"]:x["sha"] for x in tree["tree"]};out["directory_trees"][name]={"tree":b,"entries":len(dirs[name]),"truncated":False}
    out["direct_path"]=dirs["proofs"].get(ID+".lean")
    out["problem_declarations"]={d+"/"+f:b for d in ["problems","proposals"] for f,b in dirs.get(d,{}).items() if "erdos1191" in f.lower()}
    rr=[]
    for f,b in dirs["reductions"].items():
        if not f.startswith(ID+".R") or not f.endswith(".lean"):continue
        rid=f[:-5];parent=rid.rsplit(".R",1)[0];data=objectbytes(UP,b).decode()
        names=sorted({int(n) for n in re.findall(r"(?m)^\s*(?:def|abbrev)\s+H([1-9]\d*)\b",data)})
        # Check wording of main to establish that all declared children are arguments.
        tail=re.search(r"(?ms)^\s*theorem\s+main\s*:(.{0,2500}?)\s*:=\s*by",data)
        if not names or not tail or not all(re.search(r"\bH"+str(i)+r"\b",tail.group(1)) for i in names):
            out.setdefault("parse_flags",[]).append({"rid":rid,"tail":data[-1800:]})
        out["declared_reductions"][rid]={"path":"reductions/"+f,"blob":b,"target":parent,"main_type":" ".join(tail.group(1).split()) if tail else None,"children":[rid+".H"+str(i) for i in names]}
        rr.append((parent,rid))
    def closure(node):
        b=dirs["proofs"].get(node+".lean");alternatives=[]
        for parent,red in rr:
            if parent==node:
                kids=[closure(n) for n in out["declared_reductions"][red]["children"]]
                alternatives.append({"reduction":red,"complete":bool(kids) and all(x["closed"] for x in kids),"children":kids})
        return {"id":node,"proof_blob":b,"closed":bool(b or any(t["complete"] for t in alternatives)),"alternatives":alternatives}
    out["closure"]=closure(ID);out["canonical_descendant_proofs"]={"proofs/"+f:b for f,b in dirs["proofs"].items() if f.startswith(ID+".R")}
    for f in ["check.sh","batch_check.sh","batch_pr.sh","oma.sh","lint.py"]:out["source_dependencies"]["tools/"+f]=dirs["tools"].get(f)
    out["fork_main"]=api(FORK,"commits/main")["sha"]
    out["target_source_files"]={p:objectbytes(UP,b).decode() for p,b in out["problem_declarations"].items()}
    out["canonical_reduction_sources"]={e["path"]:objectbytes(UP,e["blob"]).decode() for e in out["declared_reductions"].values()}
    return out
def searchprs():
    tag=dt.date.today()-dt.timedelta(days=7);found=[];queries=[]
    for repo in [UP,FORK]:
        for state in ["is:open","is:merged merged:>="+str(tag)]:
            query="repo:"+repo+" is:pr "+state+' "'+ID+'" in:title,body'
            page=1;rows=[]
            while True:
                v=json.loads(gh("search/issues?"+url.urlencode({"q":query,"per_page":100,"page":page})))
                if v["incomplete_results"]:raise ValueError("incomplete PR search "+repo)
                rows+=v["items"]
                if len(rows)>=v["total_count"] or not v["items"]:break
                page+=1
            queries.append({"repository":repo,"query":query,"reported_total":v["total_count"],"returned":len(rows)})
            found += [(repo,r) for r in rows]
    def inspect(item):
        repo,r=item;n=r["number"];out={"repository":repo,"number":n,"title":r["title"],"state":r["state"],"url":r["html_url"],"updated":r["updated_at"]}
        try:
            files=[];i=1
            while True:
                p=api(repo,f"pulls/{n}/files?per_page=100&page={i}");files.extend(x["filename"] for x in p)
                if len(p)<100:break
                i+=1
            method="GitHub PR files API"
        except Exception:
            diff=gh(f"repos/{repo}/pulls/{n}","application/vnd.github.diff").decode(errors="replace")
            files=re.findall(r"(?m)^diff --git a/\S+ b/(\S+)$",diff);assert files
            method="GitHub PR diff"
        out.update(method=method,path_count=len(files),contains_exact=DEST in files,matching_proofs=[f for f in files if f.startswith("proofs/"+ID)],matching_reductions=[f for f in files if f.startswith("reductions/"+ID)])
        return out
    with cf.ThreadPoolExecutor(max_workers=4) as pool:
        rows=[]
        for item,f in [(p,pool.submit(inspect,p)) for p in found]:
            try:rows.append(f.result())
            except Exception as e:rows.append({"repository":item[0],"number":item[1]["number"],"gap":error(e)})
    forkheads=subprocess.run(["git","ls-remote","--heads","https://github.com/"+FORK+".git"],capture_output=True,timeout=100)
    branches=forkheads.stdout.decode(errors="replace").splitlines()
    return {"queries":queries,"results":rows,"fork_branch_names_scanned":len(branches),"fork_heads_query_exit":forkheads.returncode,"fork_names_with_exact_target_text":[l for l in branches if ID.lower() in l.lower()],"scope_note":"Search inspects named PR hits; the maintained site filing-order list supplements generic batch titles. Fork branch names alone do not inspect files on anonymous branches."}
def registries():
    out={}
    h,b,v=read_state("agent-operations","research/agent-operations/CONTROL.json")
    out["operations"]={"ref":h,"blob":b,"revision":v.get("revision"),"exact_keys":{k:t for k,t in v["tasks"].items() if k.split(":",1)[-1].lower()==ID.lower()},"descendant_keys":[k for k in v["tasks"] if k.split(":",1)[-1].lower().startswith(ID.lower()+".r")]}
    h,b,v=read_state("math-fleet-control","research/math-fleet/CONTROL.json")
    def select(x):
        if isinstance(x,dict):
            if any(k.lower()==ID.lower() or isinstance(z,str) and z.lower()==ID.lower() for k,z in x.items()):return x if len(str(x))<8000 else {k:z for k,z in x.items() if k.lower()==ID.lower() or isinstance(z,str) and z.lower()==ID.lower()}
            return {k:w for k,z in x.items() if (w:=select(z))}
        if isinstance(x,list):return [w for z in x if (w:=select(z))]
        return None
    out["legacy"]={"ref":h,"blob":b,"keys":list(v),"exact_active_fields":{k:w for k,z in v.items() if k!="events" and (w:=select(z))},"historical_event_hits":len(select(v.get("events",[])) or [])}
    ls=subprocess.run(["git","ls-remote","--heads","https://github.com/"+WORK+".git","refs/heads/research/math-fleet/w*"],capture_output=True,timeout=60)
    branches=[(r.split()[0],r.rsplit("/",1)[-1]) for r in ls.stdout.decode().splitlines() if re.search(r"/w\d+$",r)]
    def probe(pair):
        ref,w=pair;p=f"research/math-fleet/workers/{w}/STATE.json";result={"worker":w,"ref":ref}
        try:
            f=api(WORK,"contents/"+p+"?ref="+ref);s=json.loads(base64.b64decode(f["content"]))
            result["state_blob"]=f["sha"];result["any_exact_id_mention"]=ID.lower() in json.dumps(s).lower();result["target"]=s.get("problem_id") or s.get("target") or s.get("current_problem");result["status"]=s.get("status")
            if isinstance(result["target"],str) and result["target"].lower()==ID.lower():
                result["run_id"]=s.get("run_id");result["generation"]=s.get("operations_generation");result["exact_target_state"]=s
        except Exception as e:result["gap"]=error(e)
        return result
    with cf.ThreadPoolExecutor(max_workers=6) as pool:out["worker_checkpoints"]=list(pool.map(probe,branches))
    return out
report={"target":ID,"destination":DEST,"start":now(),"run":os.environ["GITHUB_RUN_ID"],"gaps":[]}
sections={"site":site_part,"canonical":canonical,"historical_signed_receipts":receipts,"pr_audit":searchprs,"registries":registries}
with cf.ThreadPoolExecutor(max_workers=5) as pool:
    for name,f in [(k,pool.submit(fn)) for k,fn in sections.items()]:
        try:report[name]=f.result()
        except Exception as e:report["gaps"].append([name,error(e)])
report["finish"]=now()
raw=(json.dumps(report,ensure_ascii=True,indent=2)+"\n").encode();pathlib.Path("released-w69-preflight.json").write_bytes(raw)
payload=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
print("W69_DEST_SHA",sha(raw))
for i in range(0,len(payload),6000):print("W69_DEST_CHUNK",i//6000,payload[i:i+6000])