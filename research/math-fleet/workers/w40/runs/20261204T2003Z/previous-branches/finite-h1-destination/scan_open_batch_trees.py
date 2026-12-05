"""Scan the actual top-level proof and reduction trees for a finite target and every descendant."""
import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, io, json, os, pathlib, re, subprocess, time, zipfile
TARGET="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1"
UP="lefttosolve2/open-math-agents";WORK="tharunekam/math-work";FORK="tharunekam/open-math-agents"
M=12; shard=int(os.environ["SHARD"])
def h(data):return hashlib.sha256(data).hexdigest()
def run(args,timeout=75,env=None):
    return subprocess.run(args,capture_output=True,timeout=timeout,env=env)
def gh(repo,path):
    for n in range(2):
        p=run(["gh","api","repos/"+repo+"/"+path],timeout=50)
        if p.returncode==0:return p.stdout
    raise RuntimeError("GitHub metadata unavailable")
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
cp=gh(WORK,"actions/artifacts/15915173602/zip")
assert h(cp)=="70d258e1442ca9692f3a5a4347b92d01764117067e12544885dee91cc7f08b70"
with zipfile.ZipFile(io.BytesIO(cp)) as z:
    records=[r.split() for r in z.read("batches.tsv").decode().splitlines() if r and r[0].isdigit()]
    declared=z.read("batches.tsv.paths").decode().splitlines()
assert len(records)==5907
q=[(int(r[0]),r[1]) for r in records if int(r[0])%M==shard]
out={"shard":shard,"modulus":M,"start":iso(),"scope_ids":[n for n,_ in q],"queue_artifact":15915173602,"confirmed":{},"unknown":{},"matching":{},"declared_matching":[],"fetch_diagnostics":[]}
for line in declared:
    v=line.split("\t")
    if len(v)==2 and int(v[0])%M==shard and v[1].split("/")[-1].startswith((TARGET+".","Erdos1191.erdos_1191.parts.i.")):out["declared_matching"].append(line)
repo=pathlib.Path("objects");repo.mkdir();run(["git","-C",str(repo),"init","--bare","-q"]); run(["git","-C",str(repo),"config","gc.auto","0"])
def cmd(args,timeout=65):
    env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0")
    return run(["git","-C",str(repo)]+args,timeout=timeout,env=env)
def cached(oid):
    return cmd(["cat-file","-e",oid+"^{commit}"]).returncode==0
def url(repo):return "https://github.com/"+repo+".git"
# Require a positive Git tree lookup on an exact reported commit, then search every descendant name.
pattern=re.compile(b"(?:100644|100755|120000) ("+b"(?:"+re.escape(TARGET.encode())+b"|"+re.escape(b"Erdos1191.erdos_1191.parts.i")+b")"+rb"(?:\.R[0-9]+|\.H[0-9]+)*\.lean)\x00(.{20})",re.S)
tree_cache={}
def family(oid):
    root=cmd(["rev-parse","--verify",oid+"^{commit}"])
    if root.returncode or root.stdout.decode().strip()!=oid:raise RuntimeError("head object unavailable")
    rootdata=cmd(["cat-file","-p",oid+"^{tree}"])
    if rootdata.returncode:raise RuntimeError("root tree unavailable")
    return_dict={}
    for prefix in ["proofs","reductions"]:
        m=re.search(rb"(?m)^040000 tree ([0-9a-f]{40})\t"+prefix.encode()+rb"$",rootdata.stdout)
        if m is None:continue
        tree=m[1].decode()
        if tree not in tree_cache:
            data=cmd(["cat-file","tree",tree])
            if data.returncode:raise RuntimeError("directory tree unavailable")
            tree_cache[tree]=[(v[1].decode(),v[2].hex()) for v in pattern.finditer(data.stdout)]
        for path,blob in tree_cache[tree]:return_dict[prefix+"/"+path]=blob
    return return_dict
def fetch(repo,refs):
    if not refs:return
    result=cmd(["-c","protocol.version=2","fetch","--quiet","--no-tags","--no-write-fetch-head","--depth=1","--filter=blob:none",url(repo),*refs],timeout=210)
    if result.returncode:
        out["fetch_diagnostics"].append({"repo":repo,"attempted":len(refs),"reason":result.stderr.decode(errors="replace")[-350:]})
def inspect(items,repo):
    absent=[oid for _,oid,_ in items if not cached(oid)]
    for i in range(0,len(absent),40):
        try:fetch(repo,absent[i:i+40])
        except Exception as ex:out["fetch_diagnostics"].append({"repo":repo,"reason":str(ex)[:100]})
    for n,oid,kind in items:
        try:
            data=family(oid)
            out["confirmed"][str(n)]={"head":oid,"basis":kind,"repository":repo}
            if data:out["matching"][str(n)]=data
            out["unknown"].pop(str(n),None)
        except Exception as ex:out["unknown"][str(n)]=str(ex)
def refs():
    ret={}
    for i in range(0,len(q),140):
        group=q[i:i+140];args=["ls-remote",url(UP)]+["refs/pull/"+str(n)+"/head" for n,_ in group]
        try:
            x=cmd(args,timeout=80)
            if not x.returncode:
                for line in x.stdout.decode().splitlines():
                    hit=re.fullmatch(r"([0-9a-f]{40})\s+refs/pull/(\d+)/head",line)
                    if hit:ret[int(hit[2])]=hit[1]
        except Exception:pass
    return ret
heads=refs()
out["advertised_upstream_count"]=len(heads)
inspect([(n,heads[n],"upstream pull ref") for n,_ in q if n in heads],UP)
# Missing upstream synthetic refs are never treated as proof of absence. Verify the actual fork/commit.
missing=[n for n,_ in q if str(n) not in out["confirmed"]]
def fallback(n):
    try:
        v=json.loads(gh(UP,"pulls/"+str(n)))
        return n,v["head"]["repo"]["full_name"],v["head"]["sha"]
    except Exception:return n,None,None
groups={}
with cf.ThreadPoolExecutor(max_workers=3) as pool:
    for n,project,oid in pool.map(fallback,missing):
        if not project or not oid:out["unknown"][str(n)]="upstream ref and REST fork identity unavailable";continue
        groups.setdefault(project,[]).append((n,oid,"PR API immutable fork head"))
for project,items in groups.items():inspect(items,project)
# Fork's all branch heads share one remote. Split deterministically across the same bounded jobs.
fr=cmd(["ls-remote","--heads",url(FORK)],timeout=70)
branches=[(x.split()[1][11:],x.split()[0]) for x in fr.stdout.decode().splitlines() if len(x.split())==2]
out["fork_advertised_heads"]=len(branches);out["fork_query_exit"]=fr.returncode
inspect([("fork:"+k,v,"fork branch ref") for idx,(k,v) in enumerate(sorted(branches)) if idx%M==shard],FORK)
if shard==0:
    try:
        a=gh(UP,"actions/artifacts/15890939108/zip")
        assert h(a)=="61d3256c61d97891aecbd85ac2bb312dcd0e05c8eb7310bff2dd8db164e06696"
        with zipfile.ZipFile(io.BytesIO(a)) as z:
            results=[]
            for f in z.infolist():
                if f.is_dir():continue
                b=z.read(f)
                if b"193655" in b or TARGET.encode() in b or "193655" in f.filename:
                    if f.filename.endswith(".json") and len(b)<75000:
                        j=json.loads(b); results.append({"entry":f.filename,"sha256":h(b),"data":j})
            out["batch_verdict_193655"]={"artifact":15890939108,"archive_sha256":h(a),"matches":results}
    except Exception as ex:out["batch_verdict_gap"]=str(ex)[:140]
out["finish"]=iso();out["run"]=os.environ["GITHUB_RUN_ID"]
data=(json.dumps(out,ensure_ascii=True,indent=2)+"\n").encode()
pathlib.Path("full-batch-paths-"+str(shard)+".json").write_bytes(data)
print("W40_BATCH_SCAN",shard,len(q),len(out["confirmed"]),len(out["unknown"]),len(out["matching"]))
packed=base64.b64encode(gzip.compress(data,mtime=0)).decode()
print("W40_FAMILY_SHA",h(data))
for i in range(0,len(packed),6000):print("W40_FAMILY_CHUNK",i//6000,packed[i:i+6000])