"""Read-only destination preflight: canonical reduction closure, PRs, operations ownership and the public site."""
import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, io, json, os, pathlib, re, subprocess, time, urllib.error, urllib.parse as url, urllib.request as req
UP="lefttosolve2/open-math-agents"; FORK="tharunekam/open-math-agents"; WORK="tharunekam/math-work"
ID="mo-460505"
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
            if re.search(r"(?:proofs|reductions|statements)/"+re.escape(ID)+r"(?:\.[RH]\d+)*\.lean\b",line):found.append(r)
            last=h
        return {"first":rows[0]["seq"],"last":rows[-1]["seq"],"last_hash":last,"http_body_sha256":meta["sha256"]},firstprev,found
    prev=None
    with cf.ThreadPoolExecutor(max_workers=3) as pool:
        for meta,line,found in pool.map(page,range(0,n,1000)):
            if prev:assert prev in line
            prev=meta["last_hash"];out["pages"].append(meta);out["matches"].extend(found)
    out["inspected_receipts"]=n;out["last_verified_entry_hash"]=prev
    return out
def fork():
    root=pathlib.Path("fork");root.mkdir();subprocess.run(["git","init","--bare","-q",str(root)],check=True)
    def g(args):return subprocess.run(["git","-C",str(root),*args],check=True,capture_output=True,timeout=180).stdout
    remote="https://github.com/"+FORK+".git";remote_refs=g(["ls-remote","--heads",remote]).decode().splitlines();ref={x.split()[1][11:]:x.split()[0] for x in remote_refs}
    sels=list(dict.fromkeys(ref.values()))
    for ix in range(0,len(sels),35):g(["-c","protocol.version=2","fetch","--no-tags","--quiet","--no-write-fetch-head","--depth=1","--filter=blob:none",remote,*sels[ix:ix+35]])
    out={"total":len(ref),"verified":{},"matches":{}};cache={}
    for n,oid in ref.items():
        assert g(["rev-parse","--verify",oid+"^{commit}"]).decode().strip()==oid
        trees={};m={}
        for p in ["proofs","reductions"]:
            tr=g(["ls-tree",oid,p]).decode().split(); 
            if not tr:continue
            trees[p]=tr[2]
            if tr[2] not in cache:
                cache[tr[2]]={}
                for line in g(["ls-tree",tr[2]]).splitlines():
                    spec,name=line.split(b"\t",1);nm=name.decode()
                    if re.fullmatch(re.escape(ID)+r"(?:\.[RH]\d+)*\.lean",nm):cache[tr[2]][nm]=spec.split()[-1].decode()
            for nm,v in cache[tr[2]].items():m[p+"/"+nm]=v
        out["verified"][n]={"head":oid,"trees":trees}
        if m:out["matches"][n]=m
    return out
report={"run":os.environ["GITHUB_RUN_ID"],"id":ID,"start":now(),"gaps":{}}
with cf.ThreadPoolExecutor(max_workers=3) as pool:
    for k,f in [(k,pool.submit(fn)) for k,fn in [("site",site_part),("signed_log",receipts),("actual_fork",fork)]]:
        try:report[k]=f.result()
        except Exception as ex:report["gaps"][k]=error(ex)
report["finish"]=now();raw=(json.dumps(report,ensure_ascii=True,indent=2)+"\n").encode();pathlib.Path("mo-460505-public-site-and-fork.json").write_bytes(raw)
z=base64.b64encode(gzip.compress(raw,mtime=0)).decode();print("MO_SCREEN_SHA",sha(raw))
for i in range(0,len(z),6000):print("MO_SCREEN_CHUNK",i//6000,z[i:i+6000])
