"""Use actual author forks and PR head commits where GitHub's synthetic open-PR refs were missing."""
import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, json, os, pathlib, re, subprocess
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
def sha(v):return hashlib.sha256(v).hexdigest()
roots=["Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1","Erdos1191.erdos_1191.parts.i","Erdos592.erdos_592"]
roots.extend(["Erdos64.erdos_64","Erdos128.erdos_128","Erdos18.erdos_18b","Erdos18.erdos_18a","Erdos18.erdos_18c","Erdos470.erdos_470.parts.i","Erdos713.erdos_713.parts.i","Erdos710.erdos_710","Erdos687.erdos_687.parts.i","Erdos712.erdos_712"])
pat=re.compile(b"(?:100644|100755|120000) ("+b"(?:"+b"|".join(re.escape(t.encode()) for t in roots)+rb")(?:\.[RH]\d+)*\.lean)\x00(.{20})",re.S)
items=json.loads(pathlib.Path(__file__).with_name("missing-batch-source-heads.json").read_text())
shard=int(os.environ["SHARD"]);M=12
rows=[r for r in items["by_pr"].values() if r[0]%M==shard]
def cmd(path,args,check=True,timeout=150):
    p=subprocess.run(["git","-C",str(path),*args],capture_output=True,env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0"),timeout=timeout)
    if check and p.returncode:raise RuntimeError(p.stderr.decode(errors="replace")[-250:])
    return p.stdout if check else p
def repo_scan(arg):
    repo,rows=arg;p=pathlib.Path("objects."+hashlib.sha256(repo.encode()).hexdigest()[:20]);p.mkdir();cmd(p,["init","-q","--bare"]);cmd(p,["config","gc.auto","0"]);result={"confirmed":{},"unknown":{},"diagnostics":[]}
    def fetch(ids):
        if not ids:return
        try:
            res=cmd(p,["-c","protocol.version=2","fetch","--quiet","--no-tags","--no-write-fetch-head","--depth=2","--filter=blob:none","https://github.com/"+repo+".git",*ids],check=False,timeout=230)
            if res.returncode:raise RuntimeError(res.stderr.decode(errors="replace")[-260:])
        except Exception as e:
            if len(ids)>1:
                m=len(ids)//2;fetch(ids[:m]);fetch(ids[m:])
            else:result["diagnostics"].append([ids[0],str(e)])
    unique=list(dict.fromkeys(r[2] for r in rows));cache={}
    for i in range(0,len(unique),32):fetch(unique[i:i+32])
    for n,project,oid,status,branch in rows:
        try:
            assert cmd(p,["rev-parse","--verify",oid+"^{commit}"]).decode().strip()==oid
            headtree=cmd(p,["rev-parse","--verify",oid+"^{tree}"]).decode().strip()
            head=cmd(p,["cat-file","-p",oid+"^{tree}"]);families={};dirs={}
            for prefix in ["proofs","reductions"]:
                m=re.search(rb"(?m)^040000 tree ([0-9a-f]{40})\t"+prefix.encode()+rb"$",head)
                if not m:continue
                tr=m[1].decode();dirs[prefix]=tr
                if tr not in cache:
                    raw=cmd(p,["cat-file","tree",tr]);cache[tr]=[(x[1].decode(),x[2].hex()) for x in pat.finditer(raw)]
                for name,b in cache[tr]:families[prefix+"/"+name]=b
            record={"repo":project,"head":oid,"root_tree":headtree,"dirs":dirs,"source":families}
            try:
                parent=cmd(p,["rev-parse",oid+"^"]).decode().strip()
                changes=cmd(p,["diff","--no-renames","--name-status",parent,oid,"--","proofs","reductions","proposals"]).decode().splitlines()
                record["first_parent"]=parent;record["first_parent_delta"]=changes
            except Exception as e:record["parent_delta_gap"]=str(e)[:260]
            result["confirmed"][str(n)]=record
        except Exception as e:result["unknown"][str(n)]={"repo":repo,"head":oid,"gap":str(e)[:250]}
    return result
out={"schema":"Previously missing synthetic Git refs resolved with actual author-fork head objects","start":iso(),"run":os.environ["GITHUB_RUN_ID"],"shard":shard,"scope":len(rows),"confirmed":{},"unknown":{},"diagnostics":[]}
groups={}
for r in rows:groups.setdefault(r[1],[]).append(r)
with cf.ThreadPoolExecutor(max_workers=3) as pool:
    for part in pool.map(repo_scan,groups.items()):
        out["confirmed"].update(part["confirmed"]);out["unknown"].update(part["unknown"]);out["diagnostics"].extend(part["diagnostics"])
out["finish"]=iso()
raw=(json.dumps(out,ensure_ascii=True,separators=(",",":"))+"\n").encode();pathlib.Path("filed-source-shard-"+str(shard)+".json").write_bytes(raw)
z=base64.b64encode(gzip.compress(raw,mtime=0)).decode();print("SOURCE_GIT_SHA",sha(raw))
for i in range(0,len(z),6000):print("SOURCE_GIT_CHUNK",i//6000,z[i:i+6000])
