"""Reuse pinned Git root-tree bindings and refresh recent/new/merged PRs through the public core REST API."""
import csv, datetime as dt, gzip, hashlib, json, os, pathlib, re, subprocess, time, urllib.parse, urllib.request, urllib.error
old=pathlib.Path("research/math-fleet/audits/20261205T0530Z-mo-460505/whole-open/whole-open-head-base-trees.tsv.gz");raw=old.read_bytes();assert hashlib.sha256(raw).hexdigest()=="9e81af984c50d89333a404a1a860fc403e521de8bd88a98b1ff031e3adf303f3"
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
def hs(b):return hashlib.sha256(b).hexdigest()
rows={};existing={}
with gzip.open(old,"rt") as f:
 for r in csv.DictReader(f,delimiter="\t"):
  n=r["number"];hh,bb=r["head_sha"],r["base_sha"];ht,bt=r["head_tree"],r["base_tree"];rows[n]=[hh,bb,ht,bt,"open",None,r["head_repository"]];existing[hh]=ht;existing[bb]=bt
assert len(rows)==47244
start=time.time();cut="2026-12-05T04:40:00Z";report={"run":os.environ["GITHUB_RUN_ID"],"start":iso(),"original_rows":len(rows),"original_sha":"9e81af984c50d89333a404a1a860fc403e521de8bd88a98b1ff031e3adf303f3","cutoff":cut,"pages":[],"rate_events":[],"read_gaps":[],"new_rows":0,"updated_rows":0,"changed_heads":[],"merge_shas":{}}
def read(url):
 attempts=0
 while True:
  try:
   req=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"released-pr-delta-audit","Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
   with urllib.request.urlopen(req,timeout=70) as r:return r.read(),r.headers
  except urllib.error.HTTPError as e:
   b=e.read();rem=e.headers.get("X-RateLimit-Remaining");reset=e.headers.get("X-RateLimit-Reset");retry=e.headers.get("Retry-After");attempts+=1
   if e.code in (403,429) and (rem=="0" or retry or b"rate limit" in b.lower()):
    wait=int(retry) if retry and retry.isdigit() else max(2,int(reset)-int(time.time())+3) if reset and rem=="0" else 65
    report["rate_events"].append([e.code,rem,reset,retry,wait])
   elif e.code in (500,502,503,504) and attempts<=4:wait=10*attempts
   else:raise
   if time.time()+wait-start>85*60:raise RuntimeError("bounded retry time expired")
   time.sleep(wait)
base="https://api.github.com/repos/lefttosolve2/open-math-agents/pulls";url=base+"?"+urllib.parse.urlencode({"state":"all","sort":"updated","direction":"desc","per_page":100});new={};report["delta_complete"]=False
try:
 while url:
  b,headers=read(url);rs=json.loads(b);recent=[r for r in rs if r["updated_at"]>=cut];report["pages"].append([url,len(rs),len(recent),hs(b),headers.get("Date"),headers.get("X-RateLimit-Remaining")])
  for r in recent:
   n=str(r["number"]);H=r["head"]["sha"];B=r["base"]["sha"];fork=r["head"]["repo"]["full_name"] if r["head"].get("repo") else None;state=r["state"];merged=r.get("merged_at")
   if n in new:continue
   if n in rows:
    report["updated_rows"]+=1
    if rows[n][0]!=H:report["changed_heads"].append([int(n),rows[n][0],H])
   elif state=="open" or merged:report["new_rows"]+=1
   elif state=="closed" and not merged:continue
   new[n]=[H,B,existing.get(H),existing.get(B),state,merged,fork]
   if merged:report["merge_shas"][n]=r.get("merge_commit_sha")
  if len(recent)<len(rs) or not re.search(r'<([^>]+)>; rel="next"',headers.get("Link","")):break
  url=re.search(r'<([^>]+)>; rel="next"',headers["Link"])[1]
 report["delta_complete"]=True
except Exception as e:report["read_gaps"].append(str(e)[:180])
report["delta_pr_numbers"]=sorted(new,key=int)
rows.update(new);WS=pathlib.Path("gitdb");WS.mkdir();env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_TERMINAL_PROMPT="0")
def git(*args,timeout=160):
 r=subprocess.run(["git","-C",str(WS),*args],capture_output=True,timeout=timeout,env=env)
 if r.returncode:raise RuntimeError(r.stderr.decode(errors="replace")[-180:])
 return r.stdout
git("init","--bare","-q");git("config","gc.auto","0")
UP="https://github.com/lefttosolve2/open-math-agents.git";F="https://github.com/tharunekam/open-math-agents.git"
def fetch(objs,remote):
 if not objs:return
 try:git("-c","protocol.version=2","fetch","--quiet","--no-tags","--no-write-fetch-head","--depth=1","--filter=tree:0",remote,*objs,timeout=230)
 except Exception as e:
  if len(objs)>1:
   k=len(objs)//2;fetch(objs[:k],remote);fetch(objs[k:],remote)
def bulk(O,R):
 ids=sorted(set(O)-set(existing))
 for i in range(0,len(ids),150):fetch(ids[i:i+150],R)
proc=subprocess.Popen(["git","-C",str(WS),"cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=env)
def bind(oid):
 if oid in existing:return existing[oid]
 proc.stdin.write(oid.encode()+b"\n");proc.stdin.flush();m=proc.stdout.readline().split()
 if len(m)!=3 or m[0].decode()!=oid or m[1]!=b"commit":raise RuntimeError("Missing commit "+oid)
 data=proc.stdout.read(int(m[2]));assert proc.stdout.read(1)==b"\n";root=re.match(rb"tree ([a-f0-9]{40})\n",data)[1].decode();existing[oid]=root;return root
canonical=git("ls-remote",UP,"refs/heads/main").split()[0].decode();frefs={s.split()[1][11:]:s.split()[0] for s in git("ls-remote","--heads",F).decode().splitlines()}
bulk([canonical]+[s for r in rows.values() for s in r[:2] if s not in existing]+[s for s in report["merge_shas"].values() if s],UP);bulk(frefs.values(),F)
report["canonical"]=[canonical,bind(canonical)];report["fork_heads"]={};report["missing_commits"]={}
for name,oid in frefs.items():
 try:report["fork_heads"][name]=[oid,bind(oid)]
 except Exception as e:report["missing_commits"]["fork:"+name]=str(e)
for n,r in rows.items():
 try:
  for i in range(2):
   if r[i+2]:continue
   try:r[i+2]=bind(r[i])
   except Exception:
    if i==0 and r[-1]:fetch([r[i]],"https://github.com/"+r[-1]+".git")
    r[i+2]=bind(r[i])
 except Exception as e:report["missing_commits"][n]=str(e)
report["merged_trees"]={}
for n,oid in report["merge_shas"].items():
 if oid:
  try:report["merged_trees"][n]=[oid,bind(oid)]
  except Exception as e:report["missing_commits"]["merged:"+n]=str(e)
proc.stdin.close();proc.wait(timeout=15);report["rows"]=rows;report["end"]=iso()
raw=(json.dumps(report,ensure_ascii=True,separators=(",",":"))+"\n").encode();pathlib.Path("released-refreshed-roots.json.gz").write_bytes(gzip.compress(raw,mtime=0))
small={k:v for k,v in report.items() if k not in ["rows","fork_heads","merged_trees","pages","merge_shas","changed_heads"]};small.update(total=len(rows),pages=len(report["pages"]),forks=len(report["fork_heads"]),recently_merged=len(report["merged_trees"]),raw_sha256=hs(raw));pathlib.Path("released-refreshed-summary.json").write_text(json.dumps(small,indent=2)+"\n");print("DELTA",len(rows),len(report["pages"]),len(report["missing_commits"]),len(report["merged_trees"]),len(report["fork_heads"]),report["canonical"],report["read_gaps"])
