"""Compare only the requested MO proof/reduction family in each actual PR head and filing base."""
import datetime as dt, gzip, hashlib, json, os, pathlib, re, subprocess
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
def h(b):return hashlib.sha256(b).hexdigest()
roster_path=pathlib.Path("roster/all-open-core-roster.json");raw=roster_path.read_bytes();meta=json.loads(raw);roster_digest=h(raw);del raw
if not meta.get("page_traversal_complete"):raise SystemExit("Upstream core pagination incomplete; a partial listing is archived by the collection job.")
part=int(os.environ["SHARD"]);K=16;target=b"mo-460505"
scope={n:r for n,r in meta["rows"].items() if int(n)%K==part};del meta["rows"]
out={"run":os.environ["GITHUB_RUN_ID"],"shard":part,"modulus":K,"started":iso(),"roster_sha256":roster_digest,"scope":len(scope),"confirmed":{},"missing":{},"possible_matches":{},"fetch_errors":[]}
p=pathlib.Path("sourcegit");p.mkdir()
env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0")
def git(args,timeout=210):
 x=subprocess.run(["git","-C",str(p),*args],capture_output=True,timeout=timeout,env=env)
 if x.returncode:raise RuntimeError(x.stderr.decode(errors="replace")[-190:])
 return x.stdout
git(["init","--bare","-q"]);git(["config","gc.auto","0"])
remote="https://github.com/lefttosolve2/open-math-agents.git"
def fetch(refs,repo):
 if not refs:return
 try:git(["-c","protocol.version=2","fetch","--quiet","--no-tags","--no-write-fetch-head","--depth=1","--filter=blob:none",repo,*refs])
 except Exception as e:
  if len(refs)>1:
   k=len(refs)//2;fetch(refs[:k],repo);fetch(refs[k:],repo)
  else:out["fetch_errors"].append([refs[0],repo,str(e)])
current=git(["ls-remote",remote,"refs/heads/main"],timeout=80).split()[0].decode()
allobjs=list(dict.fromkeys([current]+[x for r in scope.values() for x in r[:2]]))
for i in range(0,len(allobjs),100):fetch(allobjs[i:i+100],remote)
worker=subprocess.Popen(["git","-C",str(p),"cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=env)
def obj(oid,typ):
 worker.stdin.write(oid.encode()+b"\n");worker.stdin.flush();header=worker.stdout.readline().split()
 if len(header)!=3 or header[0].decode()!=oid or header[1].decode()!=typ:raise ValueError("unreadable "+typ+" "+oid)
 count=int(header[2]);data=worker.stdout.read(count);assert len(data)==count and worker.stdout.read(1)==b"\n";return data
commitcache={};rootcache={};dircache={};rx=re.compile(rb"(?:100644|100755|120000) ("+re.escape(target)+rb"(?:\.[RH]\d+)*\.lean)\x00(.{20})",re.S)
def bind(oid):
 if oid in commitcache:return commitcache[oid]
 c=obj(oid,"commit");m=re.match(rb"tree ([a-f0-9]{40})\n",c);assert m;root=m[1].decode()
 if root not in rootcache:
  r=obj(root,"tree");ds={};found={}
  for group in [b"proofs",b"reductions"]:
   mm=re.search(rb"40000 "+group+rb"\x00(.{20})",r,re.S)
   if not mm:continue
   d=mm[1].hex();ds[group.decode()]=d
   if d not in dircache:dircache[d]={x[1].decode():x[2].hex() for x in rx.finditer(obj(d,"tree"))}
   for path,val in dircache[d].items():found[group.decode()+"/"+path]=val
  rootcache[root]=[ds,found]
 ds,found=rootcache[root];commitcache[oid]=[root,ds,found];return commitcache[oid]
out["canonical"]={"head":current,"binding":bind(current)}
for n,r in scope.items():
 try:
  H,B=r[:2]
  try:head=bind(H)
  except Exception:
   if not r[2]:raise
   fetch([H],"https://github.com/"+r[2]+".git");head=bind(H)
  base=bind(B)
  out["confirmed"][n]=[H,B,head[0],base[0]]
  if head[2] or base[2]:out["possible_matches"][n]={"head":head[2],"base":base[2],"new_or_changed":{k:v for k,v in head[2].items() if base[2].get(k)!=v}}
 except Exception as e:out["missing"][n]=[r[0],r[1],str(e)[:180]]
worker.stdin.close();worker.wait(timeout=12);out["finished"]=iso();out["distinct_commit_objects"]=len(commitcache);out["distinct_root_trees"]=len(rootcache);out["distinct_proof_reduction_trees"]=len(dircache)
raw=(json.dumps(out,ensure_ascii=True,separators=(",",":"))+"\n").encode();pathlib.Path("mo-whole-open-"+str(part)+".json").write_bytes(raw);summary={k:v for k,v in out.items() if k not in ["confirmed","fetch_errors"]};summary["confirmed"]=len(out["confirmed"]);summary["report_sha256"]=h(raw);summary["fetch_error_count"]=len(out["fetch_errors"]);pathlib.Path("mo-summary-"+str(part)+".json").write_text(json.dumps(summary,indent=2)+"\n");print("MO_COMPLETE",part,len(scope),len(out["confirmed"]),len(out["missing"]),len(out["possible_matches"]),h(raw))
