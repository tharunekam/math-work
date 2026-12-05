"""Authenticate the complete filed diffs, prerequisites, upstream dispositions, and live status of earlier independent work."""
import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, io, json, os, pathlib, re, subprocess, time, urllib.request as req, urllib.parse as url, urllib.error, zipfile
UP="lefttosolve2/open-math-agents";WORK="tharunekam/math-work";SITE="https://www.lefttosolve.com"
inp=json.loads(pathlib.Path(os.environ["INPUT"]).read_bytes());ID=inp["target"];prs=inp["prs"];root=pathlib.Path("overlap");root.mkdir()
def sha(x):return hashlib.sha256(x).hexdigest()
def run(args,**kw):return subprocess.run(args,capture_output=True,timeout=kw.get("timeout",80))
def gh(repo,path):
    for n in range(2):
        p=run(["gh","api","repos/"+repo+"/"+path]); 
        if p.returncode==0:return p.stdout
    raise RuntimeError("GitHub read unavailable")
def api(repo,path):return json.loads(gh(repo,path))
def api_blob(repo,oid):
    rec=api(repo,"git/blobs/"+oid);return base64.b64decode(rec["content"])
def http(route):
    a=req.Request(SITE+route,headers={"Accept":"application/json","User-Agent":"math-fleet-existing-submission-readback/1"})
    with req.urlopen(a,timeout=36) as r:return r.read(),r.status
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
def sources():
    def one(v):
        n,head,repo=v["number"],v["head"],v["fork"];out={"metadata":v,"gaps":[]};where=root/str(n);where.mkdir()
        def git(args,timeout=120):
            p=run(["git","-C",str(where)]+args,timeout=timeout)
            if p.returncode:raise RuntimeError("git read failed "+p.stderr.decode(errors="replace")[-160:])
            return p.stdout
        git(["init","--bare","-q"])
        git(["remote","add","origin","https://github.com/"+repo+".git"])
        git(["fetch","--quiet","--no-tags","--depth=2","--filter=blob:none","origin",head])
        assert git(["rev-parse","FETCH_HEAD"]).decode().strip()==head
        c=git(["cat-file","-p",head]).decode(errors="replace");ps=re.findall(r"^parent (\w{40})$",c,re.M);assert len(ps)==1
        out["filed_head"]=head;out["parent"]=ps[0];out["tree"]=git(["rev-parse",head+"^{tree}"]).decode().strip()
        diff=git(["diff","--no-renames","--binary",ps[0],head]);(root/(str(n)+".patch")).write_bytes(diff);out["full_patch_sha256"]=sha(diff)
        changed=git(["diff","--no-renames","--name-status",ps[0],head]).decode().splitlines();out["changed"]=changed;out["submitted_files"]=[]
        for line in changed:
            mode,path=line.split("\t");assert mode=="A"
            blob=git(["rev-parse",head+":"+path]).decode().strip();raw=git(["show",head+":"+path]);assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==blob
            store=root/("source-"+str(n))/path;store.parent.mkdir(exist_ok=True,parents=True);store.write_bytes(raw)
            txt=raw.decode();record={"file":path,"blob":blob,"sha256":sha(raw),"bytes":len(raw),"imports":re.findall(r"(?m)^import ([^\n]+)",txt)}
            if path.startswith("reductions/"):
                keys=list(re.finditer(r"(?m)^def (H[1-9]\d*) : Prop :=",txt))
                record["definitions"]={}
                for i,k in enumerate(keys):
                    end=keys[i+1].start() if i+1<len(keys) else re.search(r"(?m)^theorem main\b",txt).start()
                    record["definitions"][k[1]]=txt[k.start():end].rstrip()
                record["combining_type"]=re.search(r"(?ms)^theorem main\s*:\s*(.*?)\s*:=\s*by",txt)[1]
            else:record["submitted_theorem"]=re.search(r"(?ms)^theorem OMA\.(?:solution|disproof)\s*:\s*(.*?)\s*:=",txt)[0][:240]
            out["submitted_files"].append(record)
        out["subtree_inventory"]={}
        for directory in ("proofs","reductions"):
            tree=git(["rev-parse",head+":"+directory]).decode().strip()
            allfiles=git(["ls-tree",tree]).decode(errors="replace").splitlines()
            out["subtree_inventory"][directory]={"tree":tree,"entry_count":len(allfiles),"all_files_listing_sha256":sha(("\n".join(allfiles)+"\n").encode()),"finite_family_entries":[l for l in allfiles if "\t"+ID+"." in l]}
        for k,route in [("pull","pulls/"+str(n)),("comments","issues/"+str(n)+"/comments?per_page=100"),("checks","commits/"+head+"/check-runs"),("runs","actions/runs?event=pull_request&head_sha="+head+"&per_page=100")]:
            try:
                a=api(UP,route)
                if k=="pull":out[k]={f:a.get(f) for f in ("state","mergeable","mergeable_state","merged","merged_at","changed_files","created_at","updated_at","comments","review_comments")};out[k]["head"]=a["head"]["sha"]
                if k=="comments":out[k]=[{"by":c["user"]["login"],"url":c["html_url"],"body":c["body"][:12000]} for c in a]
                if k=="checks":out[k]=[{f:c.get(f) for f in ("id","name","status","conclusion","details_url","head_sha")} for c in a["check_runs"]]
                if k=="runs":out[k]=[{f:c.get(f) for f in ("id","path","status","conclusion","head_sha","event")} for c in a["workflow_runs"]]
            except Exception as e:out["gaps"].append([k,str(e)])
        return out
    with cf.ThreadPoolExecutor(max_workers=3) as pool:
        result=[]
        for pr,f in [(q,pool.submit(one,q)) for q in prs]:
            try:result.append(f.result())
            except Exception as e:result.append({"number":pr["number"],"gap":str(e)})
    return result
def desk():
    ids=[ID]+[ID+".R1.H"+str(i) for i in range(1,5)]+[ID+".R2.H"+str(i) for i in range(1,4)]
    out={}
    def query(row):
        name,route=row
        try:
            raw,status=http(route);v=json.loads(raw);out[name]={"http":status,"sha256":sha(raw),"reply":v}
            if name.startswith("author "):
                selected=[]
                def walk(x):
                    if isinstance(x,dict):
                        if x.get("pr") in [v["number"] for v in prs]:selected.append(x)
                        else:
                            for v in x.values():walk(v)
                    elif isinstance(x,list):
                        for v in x:walk(v)
                walk(v);out[name]={"http":status,"sha256":sha(raw),"asOf":v.get("asOf"),"rows":selected}
        except urllib.error.HTTPError as e:out[name]={"http":e.code}
        except Exception as e:out[name]={"gap":str(e)}
    endpoints=[]
    for id in ids:
        endpoints.extend([(id,"/api/problems/"+id),("board "+id,"/api/desk/board?"+url.urlencode({"problem":id}))])
    for who in ["animeinc","fastnormal1"]:endpoints.append(("author "+who,"/api/pending?handle="+who))
    with cf.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(query,endpoints))
    return out
def receipts():
    info=json.loads(http("/api/receipts?after=0&limit=1")[0]);top=info["head"]["seq"];matches=[]
    def page(after):
        a=json.loads(http("/api/receipts?"+url.urlencode({"after":after,"limit":1000}))[0])
        rows=[x for x in a["receipts"] if x["seq"]<=top];assert [x["seq"] for x in rows]==list(range(after+1,min(top,after+1000)+1))
        prev=None;hit=[]
        for x in rows:
            assert sha(x["line"].encode())==x["entryHash"]
            if prev:assert prev in x["line"]
            prev=x["entryHash"]
            if ("/"+ID+".") in x["line"]:hit.append(x)
        return rows[0]["line"],prev,hit
    last=None
    with cf.ThreadPoolExecutor(max_workers=3) as pool:
        for first,end,hits in pool.map(page,range(0,top,1000)):
            if last:assert last in first
            last=end;matches+=hits
    return {"head":info["head"],"verified_entries":top,"last_hash":last,"matching":matches}
def merger():
    state=api(UP,"branches/merger-state")["commit"]["sha"];heads={str(v["number"]):v["head"] for v in prs};rep={"ref":state,"files":{}}
    for f in ["done.list","queue.tsv"]:
        blob=json.loads(gh(UP,"contents/"+f+"?ref="+state))
        call=run(["gh","api","-H","Accept: application/vnd.github.raw+json","repos/"+UP+"/contents/"+f+"?ref="+state])
        assert call.returncode==0
        lines=call.stdout.decode().splitlines()
        rep["files"][f]={"git_blob":blob["sha"],"sha256":sha(call.stdout),"matches":[l for l in lines if any(v in l or ("b"+k+"-"+v[:12]) in l for k,v in heads.items())]}
    return rep
report={"run":os.environ["GITHUB_RUN_ID"],"start":now(),"gaps":[]}
with cf.ThreadPoolExecutor(max_workers=4) as pool:
    for k,f in [(n,pool.submit(fn)) for n,fn in [("pull_requests",sources),("site",desk),("signed_receipts",receipts),("merger_state",merger)]]:
        try:report[k]=f.result()
        except Exception as e:report["gaps"].append([k,str(e)])
report["finish"]=now();dat=(json.dumps(report,ensure_ascii=True,indent=2)+"\n").encode();(root/"filed-reductions-report.json").write_bytes(dat)
pk=base64.b64encode(gzip.compress(dat,mtime=0)).decode();print("W40_OTHER_SHA",sha(dat))
for i in range(0,len(pk),6000):print("W40_OTHER_CHUNK",i//6000,pk[i:i+6000])