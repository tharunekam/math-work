"""Inspect each distinct authenticated root tree once. Fetch only root and required source-directory objects."""
import datetime as dt, gzip, hashlib, json, os, pathlib, re, subprocess
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
def hs(b):return hashlib.sha256(b).hexdigest()
raw=gzip.decompress(pathlib.Path("roster/released-refreshed-roots.json.gz").read_bytes());M=json.loads(raw);indata=hs(raw);del raw
if not M["delta_complete"]:raise SystemExit("Current changed-PR core listing is incomplete")
allroots={x for r in M["rows"].values() for x in r[2:4] if x}|{M["canonical"][1]}|{r[1] for r in M["fork_heads"].values()}|{r[1] for r in M["merged_trees"].values()}
shard=int(os.environ["SHARD"]);roots=sorted(t for t in allroots if int(t[0],16)==shard)
pr=pathlib.Path("roots");pr.mkdir();env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0")
def git(*args,timeout=220):
 r=subprocess.run(["git","-C",str(pr),*args],capture_output=True,timeout=timeout,env=env)
 if r.returncode:raise RuntimeError(r.stderr.decode(errors="replace")[-190:])
 return r.stdout
git("init","--bare","-q");git("config","gc.auto","0")
U="https://github.com/lefttosolve2/open-math-agents.git";F="https://github.com/tharunekam/open-math-agents.git"
out={"targets":os.environ["EXACT_TARGETS"].split(","),"run":os.environ["GITHUB_RUN_ID"],"start":iso(),"roster_sha256":indata,"shard":shard,"global_distinct_roots":len(allroots),"scope":len(roots),"root_bindings":{},"families":{},"missing_roots":{},"missing_directories":{},"fetch_faults":[]}
def fetch(ids,url):
 if not ids:return
 try:git("-c","protocol.version=2","fetch","--quiet","--no-tags","--no-write-fetch-head","--filter=tree:0",url,*ids)
 except Exception as e:
  if len(ids)>1:
   k=len(ids)//2;fetch(ids[:k],url);fetch(ids[k:],url)
  else:out["fetch_faults"].append([ids[0],url,str(e)[:180]])
def bulk(ids,url):
 for i in range(0,len(ids),225):fetch(ids[i:i+225],url)
bulk(roots,U)
P=subprocess.Popen(["git","-C",str(pr),"cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=env)
def obj(oid):
 P.stdin.write(oid.encode()+b"\n");P.stdin.flush();h=P.stdout.readline().split()
 if len(h)!=3 or h[0].decode()!=oid or h[1]!=b"tree":raise ValueError("missing tree "+oid)
 size=int(h[2]);buf=P.stdout.read(size);assert len(buf)==size and P.stdout.read(1)==b"\n";return buf
forkroots={q[1] for q in M["fork_heads"].values()};dirs=set();forkdirs=set()
updated_roots={t for n in M["delta_pr_numbers"] for t in M["rows"][n][2:4] if t} | {q[1] for q in M["merged_trees"].values()} | forkroots | {M["canonical"][1]}
updated_dirs=set();out["recent_W111_families"]={}
for root in roots:
 try:
  try:b=obj(root)
  except Exception:
   if root not in forkroots:raise
   fetch([root],F);b=obj(root)
  parsed=[]
  for key in [b"proofs",b"reductions"]:
   m=re.search(rb"40000 "+key+rb"\x00(.{20})",b,re.S);tree=m[1].hex() if m else None;parsed.append(tree)
   if tree:dirs.add(tree)
   if tree and root in forkroots:forkdirs.add(tree)
   if tree and root in updated_roots:updated_dirs.add(tree)
  out["root_bindings"][root]=parsed
 except Exception as e:out["missing_roots"][root]=str(e)
bulk(sorted(dirs),U)
targets=os.environ["EXACT_TARGETS"].split(",")
assert all(re.fullmatch(r"[A-Za-z0-9_.-]+",t) for t in targets)
roots_rx=b"(?:"+b"|".join(re.escape(t.encode()) for t in targets)+b")"
rx=re.compile(rb"(?:100644|100755|120000) ("+roots_rx+rb"(?:\.[RH][0-9]+)*\.lean)\x00(.{20})",re.S)
w111=re.compile(rb"(?:100644|100755|120000) (Erdos1052\.erdos_1052\.R48(?:\.[RH][0-9]+)*\.lean)\x00(.{20})",re.S)
for tr in sorted(dirs):
 try:
  try:buf=obj(tr)
  except Exception:
   if tr not in forkdirs:raise
   fetch([tr],F);buf=obj(tr)
  match={z[1].decode():z[2].hex() for z in rx.finditer(buf)}
  if match:out["families"][tr]=match
  if tr in updated_dirs:
   w={z[1].decode():z[2].hex() for z in w111.finditer(buf)}
   if w:out["recent_W111_families"][tr]=w
 except Exception as e:out["missing_directories"][tr]=str(e)
P.stdin.close();P.wait(timeout=20);out["verified_directory_count"]=len(dirs)-len(out["missing_directories"]);out["finish"]=iso()
data=(json.dumps(out,ensure_ascii=True,separators=(",",":"))+"\n").encode();pathlib.Path("source-trees-"+str(shard)+".json").write_bytes(data)
summary={k:v for k,v in out.items() if k not in ["root_bindings","families","recent_W111_families","fetch_faults"]};summary.update(verified_roots=len(out["root_bindings"]),matched_dirs=len(out["families"]),source_sha256=hs(data));pathlib.Path("source-summary-"+str(shard)+".json").write_text(json.dumps(summary,indent=2)+"\n")
print("TARGETS",shard,len(roots),len(out["root_bindings"]),len(dirs),len(out["families"]),len(out["missing_directories"]),hs(data))
