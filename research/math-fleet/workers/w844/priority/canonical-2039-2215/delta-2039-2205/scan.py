from pathlib import Path
import subprocess, json, os, datetime, tempfile, hashlib
root=Path(__file__).resolve().parent
os.chdir(root)
repo="https://github.com/lefttosolve2/open-math-agents.git"
def git(*args,timeout=180):
 p=subprocess.run(["git","-c","protocol.version=2",*args],env=dict(os.environ,GIT_NO_LAZY_FETCH="1"),capture_output=True,check=False,timeout=timeout)
 if p.returncode:raise RuntimeError("git "+args[0]+" failed: "+p.stderr.decode(errors="replace")[-1900:])
 return p.stdout
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def save(name,obj):Path(name).write_text(json.dumps(obj,indent=2)+"\n")
def refs(ns):
 fields=git("ls-remote",repo,*["refs/pull/"+str(n)+"/head" for n in ns]).decode().splitlines()
 return {int(s.split()[1].split("/")[2]):s.split()[0] for s in fields}
def fetch(objs,filter_string):
 if not objs:return
 missing=[]
 for sha in sorted(set(objs)):
  probe=subprocess.run(["git","-C","objects","cat-file","-e",sha],env=dict(os.environ,GIT_NO_LAZY_FETCH="1"),capture_output=True)
  if probe.returncode:missing.append(sha)
 if missing:git("-C","objects","fetch","--quiet","--no-tags","--no-auto-maintenance","--no-write-fetch-head","--depth=1","--filter="+filter_string,repo,*missing,timeout=300)
def gettype(obj):return git("-C","objects","cat-file","-t",obj).decode().strip()
def tree(obj):
 raw=git("-C","objects","cat-file","tree",obj)
 assert hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==obj
 out={};at=0
 while at<len(raw):
  space=raw.index(b" ",at);nul=raw.index(b"\0",space);name=raw[space+1:nul].decode()
  perms=raw[at:space];sha=raw[nul+1:nul+21].hex();at=nul+21
  out[name]=("tree" if perms==b"40000" else "blob",sha)
 return out
records=json.loads(Path("batch.json").read_text());prefixes=json.loads(Path("families.json").read_text());nums=[r["number"] for r in records]
if not Path("objects").exists():git("init","--bare","-q","objects")
first=refs(nums);assert set(first)==set(nums),[n for n in nums if n not in first]
start=now();save("heads-before.json",first);print("Pinned",len(first),"public PR heads",flush=True)
fetch(first.values(),"tree:0")
trees={n:git("-C","objects","cat-file","commit",sha).splitlines()[0].split()[1].decode() for n,sha in first.items()}
fetch(trees.values(),"tree:0")
dirs={n:{d:v[1] for d,v in tree(t).items() if d in ["proofs","reductions"] and v[0]=="tree"} for n,t in trees.items()}
save("directories.json",dirs);print("Root and two-child tree IDs fully resolved:",len(dirs),flush=True)
all_dirs=sorted({v for dr in dirs.values() for v in dr.values()})
# These two tree levels are flat in the canonical repository. Individual tree
# objects, without their proof blobs, reconstruct every exact path in scope.
index_path=Path("tree-prefix-index.json")
index=json.loads(index_path.read_text()) if index_path.exists() else {}
for i,sha in enumerate(all_dirs):
 if sha in index:continue
 try:
  d=tree(sha)
 except RuntimeError:
  fetch([sha],"tree:0")
  d=tree(sha)
 hits={p:v[1] for p,v in d.items() if p.endswith(".lean") and any(p[:-5]==f or p[:-5].startswith(f+".") for f in prefixes)}
 index[sha]={"count":len(d),"matches":hits}
 if i%10==9 or i+1==len(all_dirs):
  save("tree-prefix-index.json",index)
  print("Verified",i+1,"of",len(all_dirs),"directory trees",flush=True)
last=refs(nums);changed=[n for n in nums if first[n]!=last.get(n)]
result=[]
for n in nums:
 x={"number":n,"head_before":first[n],"head_after":last.get(n),"tree":trees[n],"directories":dirs[n],"rows":{k:index[v]["count"] for k,v in dirs[n].items()},"matches":[[k+"/"+p,b] for k,v in dirs[n].items() for p,b in index[v]["matches"].items()],"complete":n not in changed}
 result.append(x)
report=dict(observed_start=start,observed_finish=now(),repo=repo,method="Two stable public pull refs enclose complete immutable top-level proofs and reductions filename-tree lookups. Proof bodies are unnecessary to establish path absence.",prefixes=prefixes,initial_heads=len(first),unique_directory_trees=len(index),changed_pulls=changed,records=result)
save("native-public-tree-result.json",report)
print("RESULT",len(result),"changed",changed,"positive",[(r["number"],len(r["matches"])) for r in result if r["matches"]],flush=True)
