"""For every authenticated filing head, compare the actual proof and reduction directories with pinned upstream Git trees."""
import base64, datetime as dt, gzip, hashlib, json, os, pathlib, re, subprocess
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
def sha(b):return hashlib.sha256(b).hexdigest()
p=pathlib.Path("allgit");p.mkdir()
def git(*args,timeout=240):
    z=subprocess.run(["git","-C",str(p),*args],capture_output=True,timeout=timeout,env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0"))
    if z.returncode:raise RuntimeError(z.stderr.decode(errors="replace")[-220:])
    return z.stdout
git("init","-q","--bare");git("config","gc.auto","0")
remote="https://github.com/lefttosolve2/open-math-agents.git"
id="mo-460505";directions=("proofs","reductions")
pattern=re.compile(re.escape(id)+r"(?:\.[RH][0-9]+)*\.lean$")
manifest=json.loads(pathlib.Path(__file__).with_name("authenticated-source-heads.json").read_text())
idx=int(os.environ["SHARD"]);count=12
scope={n:oid for n,oid in manifest["head_by_pr"].items() if int(n)%count==idx}
result={"run":os.environ["GITHUB_RUN_ID"],"shard":idx,"start":iso(),"scope_count":len(scope),"revised_open_heads":{},"confirmed":{},"missing":{},"relative_trees":{},"diagnostics":[],"target_matches":{}}
current=git("ls-remote",remote,"refs/heads/main").split()[0].decode()
def fetch(ids):
    if not ids:return
    try:git("-c","protocol.version=2","fetch","--quiet","--no-tags","--no-write-fetch-head","--depth=1","--filter=blob:none",remote,*ids,timeout=250)
    except Exception as e:
        if len(ids)>1:
            mid=len(ids)//2;fetch(ids[:mid]);fetch(ids[mid:])
        else:result["diagnostics"].append({"head":ids[0],"git":str(e)[:250]})
fetch([current])
def dirs(oid):
    allb=git("cat-file","-p",oid+"^{tree}")
    return {d:m[1].decode() for d in directions if (m:=re.search(rb"(?m)^040000 tree ([a-f0-9]{40})\t"+d.encode()+rb"$",allb))}
canonical=dirs(current);basenames={}
for name,tree in canonical.items():
    sels={}
    for line in git("ls-tree",tree).splitlines():
        bits,path=line.split(b"\t",1);f=path.decode()
        if pattern.fullmatch(f):sels[f]=bits.split()[-1].decode()
    basenames[name]=sels
result["canonical"]={"observed_main":current,"dirs":canonical,"target_files":basenames}
confirmed_origin={}
for group in [list(scope)[i:i+150] for i in range(0,len(scope),150)]:
    try:
        for row in git("ls-remote",remote,*["refs/pull/"+str(n)+"/head" for n in group],timeout=90).decode().splitlines():
            oid,ref=row.split();n=ref.split("/")[2];confirmed_origin[n]=oid
            if n in scope and oid!=scope[n]:result["revised_open_heads"][n]={"pinned":scope[n],"advertised_now":oid}
    except Exception as e:result["diagnostics"].append({"ls_remote":str(e)[:220]})
oidlist=list(dict.fromkeys([*scope.values(),*confirmed_origin.values()]))
for i in range(0,len(oidlist),45):fetch(oidlist[i:i+45])
target_source={}
def analyze(oid):
    assert git("rev-parse","--verify",oid+"^{commit}").decode().strip()==oid
    return_dirs=dirs(oid);matched={}
    for d,tree in return_dirs.items():
        key=d+"/"+tree
        if key not in result["relative_trees"]:
            lines=git("diff-tree","--no-renames","--no-commit-id","--abbrev=40","--raw","-r","--diff-filter=AMT",canonical[d],tree).decode().splitlines() if tree!=canonical[d] else []
            changes={}
            for line in lines:
                spec,filename=line.split("\t",1);bits=spec.split()
                if filename.endswith(".lean"):changes[filename]=[bits[-1],bits[-2]]
            result["relative_trees"][key]=changes
            if basenames[d]:
                t={}
                for line in git("ls-tree",tree).splitlines():
                    spec,f=line.split(b"\t",1);fn=f.decode()
                    if pattern.fullmatch(fn):t[fn]=spec.split()[-1].decode()
            else:t={fn:di[1] for fn,di in changes.items() if pattern.fullmatch(fn)}
            target_source[key]=t
        for fn,b in target_source[key].items():matched[d+"/"+fn]=b
    return {"head":oid,"dirs":return_dirs},matched
for n,oid in scope.items():
    try:
        rec,m=analyze(oid);result["confirmed"][n]=rec
        if m:result["target_matches"][n]=m
        if n in result["revised_open_heads"]:
            r2,x=analyze(confirmed_origin[n]);result["confirmed"][n+"@updated"]=r2
            if x:result["target_matches"][n+"@updated"]=x
    except Exception as e:result["missing"][n]=str(e)[:250]
result["end"]=iso()
raw=(json.dumps(result,ensure_ascii=True,separators=(",",":"))+"\n").encode()
pathlib.Path("universal-real-heads-"+str(idx)+".json").write_bytes(raw)
summ={k:v for k,v in result.items() if k not in ["relative_trees","confirmed"]};summ["confirmed_count"]=len(result["confirmed"]);summ["complete_report_sha256"]=sha(raw);summ["complete_report_bytes"]=len(raw);summ["distinct_git_directories"]=len(result["relative_trees"])
def emit(tag,data):
    z=base64.b64encode(gzip.compress(data,mtime=0)).decode();print(tag+"_SHA",sha(data))
    for i in range(0,len(z),6000):print(tag+"_CHUNK",i//6000,z[i:i+6000])
emit("MO_REAL_TREE",(json.dumps(summ,ensure_ascii=True,indent=2)+"\n").encode())
emit("UNIVERSAL_REAL_PATHS",raw)
