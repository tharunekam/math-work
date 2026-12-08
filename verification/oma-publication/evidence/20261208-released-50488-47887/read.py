"""Reconcile the original four immediate intakes, their owner's registered grouped chain, and six later children."""
import concurrent.futures,datetime,hashlib,json,pathlib,subprocess,sys,time,urllib.error,urllib.parse,urllib.request
H=pathlib.Path(__file__).resolve().parent
p=json.loads((H/"candidates.json").read_text())
out=pathlib.Path("priority");out.mkdir(exist_ok=True)
def git(repo,*args,raw=False):
    v=subprocess.check_output(["git","-C",repo,*args])
    return v if raw else v.decode().strip()
def get(url):
    req=urllib.request.Request(url,headers={"Accept":"application/json","User-Agent":"open-math-agents-signed-priority/1"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req,timeout=20) as res:
                return res.read()
        except Exception:
            if attempt==2: raise
            time.sleep(attempt+1)
def write(f,s):
    (out/f).write_bytes(s)
def query(label,endpoint,**args):
    try:
        d=get("https://lefttosolve.com/api/"+endpoint+"?"+urllib.parse.urlencode(args))
    except urllib.error.HTTPError as error:
        body=error.read()
        write(label+"-http-"+str(error.code)+".txt",body)
        print("FIRST_PARTY_HTTP_ERROR",label,error.code,body[:240].decode(errors="replace"),flush=True)
        raise
    write(label+".json",d)
    v=json.loads(d)
    if "earliest" not in v: raise ValueError("missing earliest in "+label)
    print("FIRST_PARTY_EXACT",label,json.dumps(v,separators=(",",":")),flush=True)
    return v
def oid(path):
    v=git("canonical","ls-tree","HEAD","--",path)
    if not v:return None
    mode,kind,b,actual=v.split(maxsplit=3)
    assert mode=="100644" and kind=="blob" and actual==path
    return b
def one(z):
    i,row=z
    path=row["path"]
    raw=git("intake","show","HEAD:"+row["source"],raw=True)
    rec=git("intake","show","HEAD:"+row["receipt"],raw=True)
    assert hashlib.sha256(raw).hexdigest()==row["sha256"]
    assert hashlib.sha256(rec).hexdigest()==row["receipt_sha256"]
    assert hashlib.sha1(("blob "+str(len(raw))+"\x00").encode()+raw).hexdigest()==row["blob"]
    r=json.loads(rec)
    assert r["file"]==path and r["ok"] is True and not r["errors"] and r["verdict"]=="accepted"
    expected=row["prerequisite_blob"];actual=oid(row["prerequisite_path"]);self_blob=oid(path)
    args={"paths":path,"view":"earliest"}
    signed=query(str(i)+"-signed","queue",**args)
    pending=query(str(i)+"-pending-canonical","pending",by="lefttosolve2",**args)
    issuer=query(str(i)+"-pending-original","pending",by="tharunekam",**args)
    return {**row,"canonical":self_blob,"canonical_parent":actual,"direct_parent_matches":actual==expected,
        "stock_target":r.get("target"),"stock_verdict":r.get("verdict"),"live_mode":signed.get("live"),
        "signed":signed["earliest"].get(path),"pending_all":"unfiltered endpoint requires an author; all-author open GitHub PR search is separate",
        "pending_canonical":pending["earliest"].get(path),"pending_issuer":issuer["earliest"].get(path),
        "observed":datetime.datetime.now(datetime.timezone.utc).isoformat()}
assert git("intake","rev-parse","HEAD")==p["registry"]
results=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    futures={pool.submit(one,v):v for v in enumerate(p["items"])}
    for future in concurrent.futures.as_completed(futures):
        i,row=futures[future]
        try:
            r=future.result();results.append(r)
            print("ORIGINAL_RELEASE_PATH",json.dumps(r,separators=(",",":")),flush=True)
        except Exception as e:
            error={"path":row["path"],"error":repr(e)}
            print("INCOMPLETE_RELEASE_PATH",json.dumps(error),flush=True);results.append(error)
summary={"canonical":git("canonical","rev-parse","HEAD"),"intake":p["registry"],"rows":results,
    "registered_groups":p["groups"],"parent_landings":p["landings"]}
write("summary.json",(json.dumps(summary,indent=2)+"\n").encode())
if any("error" in r for r in results):
    sys.exit(1)
