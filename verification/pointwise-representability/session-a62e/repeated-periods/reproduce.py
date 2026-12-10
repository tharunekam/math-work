import base64, hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, time, traceback, urllib.request, zipfile
from pathlib import Path
import zstandard

import tempfile
BASE=Path(tempfile.mkdtemp(prefix="sun-repeated-"))
BASE.mkdir(parents=True,exist_ok=True)
RT=BASE/"runtime"; RT.mkdir(exist_ok=True)
PROJECT=BASE/"project"; PROJECT.mkdir(exist_ok=True)
PREFIX="lean-4.33.1-linux/"
URL="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
MAX_SELECTED=850*1024*1024
BINARIES={"lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
DEPS=[["PrimitiveOrderStep","fe959b326443952305311bcb8e18db9ff9e98589"],["SunGlobalOffsetInjection","6ed20806de1fd8fb9180163f104589c9045148ea"],["SunSieveCapacity","d5a2a454b078aca56f7edc769b929923babef51f"],["SunSieveWindows","d4e0c251e8e6bee833b93343e5ede42f9a966523"],["SunParitySieveCell","f7424bccfea611ed001d7f9fcb81f791bae848fd"],["SunParitySieveCount","cfd74f3439ee47f6d2251f5c50b3e8ff667cfd6f"],["SunThreeColumnsA639","94583576b3ab80f5ae834238effc0b4e64af036f"]]
CANDIDATE="49451bf928f983fbb6e5105267e46049ac5a09b5"
FLAGS=["-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-DwarningAsError=true","-DElab.async=false","-DmaxHeartbeats=4000000","-DmaxRecDepth=4096","--json"]
now=time.monotonic()
def emit(label,obj): print(label,json.dumps(obj,ensure_ascii=True,separators=(",",":")),flush=True)
def sha(data):return hashlib.sha256(data).hexdigest()
def gitsha(data):return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def require(test,msg):
 if not test:raise ValueError(msg)
def safe_error(exc):return type(exc).__name__+":"+str(exc)[:300]
def get(url,timeout=60):
 return urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"math-work-a62e-init-verification"}),timeout=timeout)
class Hashed:
 def __init__(self,stream):self.raw=stream;self.digest=hashlib.sha256();self.n=0;self.last=0
 def read(self,n=-1):
  data=self.raw.read(n);self.digest.update(data);self.n+=len(data)
  if self.n-self.last>128*1024*1024:
   emit("STREAM",{"bytes":self.n,"seconds":round(time.monotonic()-now,2)});self.last=self.n
  return data
 def readable(self):return True
def selected(name):
 if name in (PREFIX+"bin/lean",PREFIX+"bin/leanchecker"):return True
 if name.startswith(PREFIX+"lib/lean/") and name.endswith(".so") and name.count("/")==3:return True
 if name.startswith(PREFIX+"lib/") and name.count("/")==2 and ".so" in name and not any(t in name for t in ("LLVM","clang")):return True
 root=PREFIX+"lib/lean/"
 if not name.startswith(root):return False
 suffix=name[len(root):]
 is_init=suffix.startswith("Init/") or suffix.startswith("Init.")
 return is_init and suffix.endswith((".olean",".olean.server",".olean.private",".ir",".ir.sig"))
def install():
 hashed=Hashed(get(URL,90))
 reader=zstandard.ZstdDecompressor().stream_reader(hashed)
 chosen=[];size=0;facets={}
 with tarfile.open(fileobj=reader,mode="r|",bufsize=1024*1024) as archive:
  for item in archive:
   if not selected(item.name):continue
   require(item.name.startswith(PREFIX) and ".." not in Path(item.name).parts,"unsafe path")
   target=RT/item.name;target.parent.mkdir(parents=True,exist_ok=True)
   if item.isreg():
    size+=item.size
    require(size<MAX_SELECTED,"Init-only byte cap exceeded")
    require(shutil.disk_usage(RT).free>item.size+128*1024*1024,"free-space reserve")
    digest=hashlib.sha256()
    with archive.extractfile(item) as f, target.open("wb") as out:
     while data:=f.read(1024*1024):out.write(data);digest.update(data)
    target.chmod(item.mode)
    chosen.append({"path":item.name,"bytes":item.size,"sha256":digest.hexdigest()})
   elif item.issym():
    require(not Path(item.linkname).is_absolute() and ".." not in Path(item.linkname).parts,"unsafe symlink")
    target.symlink_to(item.linkname);chosen.append({"path":item.name,"symlink":item.linkname})
   else:raise ValueError("unexpected member type "+item.name)
   for ext in (".olean.private",".olean.server",".olean",".ir.sig",".ir"):
    if item.name.endswith(ext):
     facets[ext]=facets.get(ext,0)+1;break
 while reader.read(1024*1024):pass
 while hashed.read(1024*1024):pass
 require(hashed.n==570405234 and hashed.digest.hexdigest()==ARCHIVE,"release digest mismatch; no executable run")
 for name,expected in BINARIES.items():
  require(sha((RT/PREFIX/"bin"/name).read_bytes())==expected,"binary digest "+name)
 require(facets.get(".olean",0)>0 and facets.get(".olean.server",0)>0 and facets.get(".olean.private",0)>0,"incomplete facets")
 return {"source_url":URL,"release_sha256":ARCHIVE,"archive_bytes":hashed.n,"all_archive_bytes_hashed_before_execution":True,
   "binary_sha256":BINARIES,"selected_bytes":size,"selected_files":len(chosen),"facets":facets,
   "manifest_sha256":sha(json.dumps(chosen,sort_keys=True,separators=(",",":")).encode()),
   "seconds":round(time.monotonic()-now,3)}
report={"status":"started","session":"sess-20261210-0100-a62e","method":"one-pass hash-authenticated official Lean release, binaries/shared libraries and Init-only facets",
        "registered_problem_solved":False,"official_checker_run":False,"external_verifier":False,
        "commands":[],"sources":[],"named_axioms":{}}
logs={}
def run(label,argv,env,timeout=600):
 t=time.monotonic()
 try:
  p=subprocess.run(argv,cwd=PROJECT,env=env,capture_output=True,timeout=timeout)
  code,out,err=p.returncode,p.stdout,p.stderr
 except subprocess.TimeoutExpired as e:
  code,out,err=124,e.stdout or b"",e.stderr or b""
 logs[label+".stdout"]=out;logs[label+".stderr"]=err
 record={"label":label,"argv":argv,"cwd":str(PROJECT),"exit_code":code,"seconds":round(time.monotonic()-t,3),
         "stdout_bytes":len(out),"stderr_bytes":len(err),"stdout_sha256":sha(out),"stderr_sha256":sha(err)}
 report["commands"].append(record)
 emit("COMMAND",record)
 if code!=0:
  emit("DIAGNOSTIC",{"label":label,"stdout":out.decode(errors="replace")[:7000],"stderr":err.decode(errors="replace")[:3500]})
 return code,out,err
def archive_report():
 data=json.dumps(report,indent=2,ensure_ascii=False).encode()+b"\n"
 f=io.BytesIO()
 with zipfile.ZipFile(f,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
  archive.writestr("receipt.json",data)
  for path,contents in logs.items():archive.writestr("logs/"+path,contents)
 emit("RESULT",{"status":report["status"],"receipt_sha256":sha(data),"receipt_bytes":len(data),"zip_bytes":len(f.getvalue()),"zip_sha256":sha(f.getvalue())})
 print("PACKET_BASE64",base64.b64encode(f.getvalue()).decode(),flush=True)
report["runtime"]=install()
emit("RUNTIME",report["runtime"])
bindir=RT/PREFIX/"bin";lean=str(bindir/"lean");checker=str(bindir/"leanchecker")
env=dict(os.environ,LEAN_PATH=str(PROJECT),LEAN_NUM_THREADS="2")
env["PATH"]=str(bindir)+os.pathsep+env.get("PATH","")
env.pop("LEAN_SYSROOT",None)
code,out,err=run("lean-version",[lean,"--version"],env,30)
require(code==0 and b"version 4.33.1" in out and b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in out,"wrong Lean release")
report["lean_version"]=out.decode().strip()

# Invoke from a clean checkout of the research branch. Git blob SHA-1 is
# independently recomputed before every compile; SHA256 is in the receipt.
(PROJECT/"lemmas").mkdir(exist_ok=True)
sources=[]
for k,b in DEPS:
 p=Path("lemmas")/(k+".lean")
 raw=p.read_bytes()
 require(gitsha(raw)==b,"unexpected dependency: "+k)
 (PROJECT/p).write_bytes(raw)
 sources.append((k,b,raw.decode()))
base_report={'registered_problem_solved':False,'official_checker_run':False,'session':'sess-20261210-0100-a62e','runtime':report['runtime'],'lean_version':report['lean_version'],'flags':FLAGS,'source_commit_dependencies':'393eb249cab8ef28e6d0aa4a20774e0e749eb6c2'}
report=dict(base_report,status="started",commands=[],sources=[],named_axioms={})
logs={}
def buildone(k,b,c,owned=False):
 path='lemmas/'+k
 name='lemmas.'+k
 raw=(PROJECT/(path+'.lean')).read_bytes()
 require(gitsha(raw)==b and raw==c.encode(),'wrong source bytes')
 s={'module':name,'git_blob':b,'sha256':sha(raw),'bytes':len(raw),'status':'started','theorems':[]}
 report['sources'].append(s)
 obj=PROJECT/(path+'.olean')
 code,out,err=run(k+'-compile',[lean,*FLAGS,'-o',path+'.olean',path+'.lean'],env)
 require(code==0 and not err,'compilation failed '+k)
 if owned:require(not out,'owned compile noisy')
 else:require(all(json.loads(t)['severity']=='information' for t in out.decode().splitlines() if t.strip()),'unexpected diagnostic')
 s['olean_sha256']=sha(obj.read_bytes())
 code,out,err=run(k+'-fresh-kernel',[checker,'--fresh','--verbose',name],env)
 require(code==0 and not err and ('replaying '+name+' with --fresh') in out.decode(),'kernel failure '+name)
 require(sha(obj.read_bytes())==s['olean_sha256'],'object changed')
 s['status']='compiled_and_replayed'
 print('REPLAY_OK',k)
for dep in sources:buildone(*dep)
deps_report=json.loads(json.dumps(report))
deps_logs=logs.copy()
def verify_own(c,b):
 global report,logs
 report=json.loads(json.dumps(deps_report))
 logs=deps_logs.copy()
 try:
  name="SunRepeatedPeriodsA62e"
  require(len(report["sources"])==7 and all(m["status"]=="compiled_and_replayed" for m in report["sources"]),"missing dependency checks")
  require(gitsha(c.encode())==b,"source mismatch")
  require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",c),"unexpected code")
  (PROJECT/"lemmas"/(name+".lean")).write_text(c)
  buildone(name,b,c,True)
  entry=report["sources"][-1]
  entry["theorems"]=[name+"."+x for x in re.findall(r"^theorem (\w+)",c,re.M)]
  require(len(entry["theorems"])==8,"census")
  audit="prelude\nimport lemmas."+name+"\n\n"+"".join("#check @_root_."+n+"\n#print axioms _root_."+n+"\n" for n in entry["theorems"])
  auditname="Audit"+name+".lean";(PROJECT/auditname).write_text(audit)
  logs[auditname]=audit.encode()
  code,out,err=run(name+"-axioms",[lean,*FLAGS,auditname],env,120)
  if code!=0 or err:
   raise ValueError("axiom_audit_failed")
  msgs=[json.loads(line) for line in out.decode().splitlines() if line.strip()]
  require(len(msgs)==2*len(entry["theorems"]),"wrong audit size "+name)
  byline={m["pos"]["line"]:m["data"] for m in msgs if m.get("severity")=="information"}
  for i,n in enumerate(entry["theorems"]):
   typ=byline.get(4+2*i,"");ax=byline.get(5+2*i,"")
   require(n in typ,"missing type "+n)
   if ax=="'"+n+"' does not depend on any axioms":axs=[]
   else:
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",ax,re.S)
    require(m and m.group(1)==n,"missing axioms "+n)
    axs=[s.strip() for s in m.group(2).split(",") if s.strip()]
   require(set(axs)<={"propext","Classical.choice","Quot.sound"},"unapproved axiom "+n)
   report["named_axioms"][n]={"type":typ,"axioms":axs,"report":ax}

  entry["status"]="accepted"
  report["status"]="accepted"
 except Exception as exc:
  report["status"]="failed"
  report["exception"]=str(exc)
  print("FAIL",traceback.format_exc())
 finally:
  archive_report()

verify_own(Path("lemmas/SunRepeatedPeriodsA62e.lean").read_bytes().decode(),CANDIDATE)
if report["status"]!="accepted":sys.exit(1)
