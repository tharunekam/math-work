import base64, hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, time, traceback, urllib.request, zipfile
from pathlib import Path
import zstandard

BASE=Path("/workspace/scratch/988119e5cd2e/a62e-init-decoder")
BASE.mkdir(parents=True,exist_ok=True)
RT=BASE/"runtime"; RT.mkdir(exist_ok=True)
PROJECT=BASE/"project"; PROJECT.mkdir(exist_ok=True)
PREFIX="lean-4.33.1-linux/"
URL="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
MAX_SELECTED=850*1024*1024
BINARIES={"lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
FILES=[("SunDigitArithmeticDataA62e","57cb40bae77d0426559b48c6c60fff0d075fe8f5","5759929acbd49b936deecc90e7927db3deeadb0560f6b514fb65cf37f3b5b750",7)]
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
def fetch(name,blob,expected,num):
 url="https://api.github.com/repos/tharunekam/math-work/git/blobs/"+blob
 payload=json.load(get(url,40))
 b=base64.b64decode(payload["content"])
 require(gitsha(b)==blob and sha(b)==expected,"frozen source mismatch: "+name)
 path=PROJECT/(name+".lean");path.write_bytes(b)
 require(path.read_bytes()==b,"source write mismatch")
 names=[name+"."+s for s in re.findall(r"^theorem (\w+)",b.decode(),re.M)]
 require(len(names)==num,(name,len(names),num))
 return {"module":name,"git_blob":blob,"sha256":expected,"bytes":len(b),"theorems":names}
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
try:
 for item in FILES:
  record=fetch(*item);report["sources"].append(record)
  emit("SOURCE",{"module":record["module"],"bytes":record["bytes"],"git_blob":record["git_blob"]})
 if os.environ.get("A62E_REUSE_RUNTIME") == "1":
  for tool,digest in BINARIES.items():
   require(sha((RT/PREFIX/"bin"/tool).read_bytes())==digest,"existing binary mismatch "+tool)
  report["runtime"]=json.loads('{"source_url":"https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst","release_sha256":"890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235","archive_bytes":570405234,"all_archive_bytes_hashed_before_execution":true,"binary_sha256":{"lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550","leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"},"selected_bytes":634305289,"selected_files":3179,"facets":{".olean":631,".olean.server":631,".olean.private":631,".ir.sig":631,".ir":631},"manifest_sha256":"6b12d3c22b6bf6cac1a95b51448153976dcada85e63332e4722835808cfa773e","seconds":31.554}')
  report["runtime"]["reused_same_authenticated_process_workspace"]=True
  report["runtime"]["original_install_receipt_sha256"]="c1d4343df92c88ac96330f8026bf275555f42b75aec48be97d6c827055269fe2"
 else:
  report["runtime"]=install()
 emit("RUNTIME",report["runtime"])
 bindir=RT/PREFIX/"bin";lean=str(bindir/"lean");checker=str(bindir/"leanchecker")
 env=dict(os.environ,LEAN_PATH=str(PROJECT),LEAN_NUM_THREADS="2")
 env["PATH"]=str(bindir)+os.pathsep+env.get("PATH","")
 env.pop("LEAN_SYSROOT",None)
 code,out,err=run("lean-version",[lean,"--version"],env,30)
 require(code==0 and b"version 4.33.1" in out and b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in out,"wrong Lean release")
 report["lean_version"]=out.decode().strip()
 depname="SunPeelingCertificateA639"
 depblob="31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f"
 depsha="681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686"
 dep_obj=PROJECT/(depname+".olean")
 if os.environ.get("A62E_REUSE_RUNTIME")!="1":
  fetch(depname,depblob,depsha,15)
  code,out,err=run("certificate-compile",[lean,*FLAGS,"-o",str(dep_obj),depname+".lean"],env)
  require(code==0 and not out and not err,"dependency did not compile cleanly")
 require(sha((PROJECT/(depname+".lean")).read_bytes())==depsha,"wrong frozen certificate")
 report["dependency"]={"module":depname,"git_blob":depblob,"source_sha256":depsha,"olean_sha256":sha(dep_obj.read_bytes()),"same_workspace_direct_compile":True}
 emit("DEPENDENCY",report["dependency"])
 for entry in report["sources"]:
  name=entry["module"]
  obj=PROJECT/(name+".olean")
  code,out,err=run(name+"-compile",[lean,*FLAGS,"-o",str(obj),name+".lean"],env)
  if code!=0 or out or err:
   entry["status"]="compiler_failed_or_noisy"
   if name=="SunPeelingCertificateA639":break
   continue
  entry["olean_sha256"]=sha(obj.read_bytes());entry["olean_bytes"]=obj.stat().st_size
  audit="prelude\nimport "+name+"\n\n"+"".join("#check @_root_."+n+"\n#print axioms _root_."+n+"\n" for n in entry["theorems"])
  auditname="Audit"+name+".lean";(PROJECT/auditname).write_text(audit)
  logs[auditname]=audit.encode()
  code,out,err=run(name+"-axioms",[lean,*FLAGS,auditname],env,120)
  if code!=0 or err:
   entry["status"]="axiom_audit_failed";continue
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
  code,out,err=run(name+"-fresh-kernel",[checker,"--fresh","--verbose",name],env)
  if code!=0 or err or ("replaying "+name+" with --fresh") not in out.decode():
   entry["status"]="fresh_kernel_failed";continue
  require(sha(obj.read_bytes())==entry["olean_sha256"],"object changed")
  require(sha((PROJECT/(name+".lean")).read_bytes())==entry["sha256"],"source changed")
  entry["status"]="accepted";emit("MODULE_ACCEPTED",{"module":name,"named_audits":len(entry["theorems"])})
 report["status"]="accepted" if len(report["sources"])==len(FILES) and all(s.get("status")=="accepted" for s in report["sources"]) else "partial_or_failed"
except Exception as error:
 report["status"]="exception";report["exception"]=safe_error(error);report["traceback"]=traceback.format_exc()
 emit("EXCEPTION",{"error":report["exception"],"traceback":report["traceback"]})
finally:
 report["elapsed_seconds"]=round(time.monotonic()-now,3)
 archive_report()
