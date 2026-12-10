import base64, hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, time, traceback, urllib.request, zipfile
from pathlib import Path
import zstandard

import tempfile
BASE=Path(tempfile.mkdtemp(prefix="sun-blocks-"))
BASE.mkdir(parents=True,exist_ok=True)
RT=BASE/"runtime"; RT.mkdir(exist_ok=True)
PROJECT=BASE/"project"; PROJECT.mkdir(exist_ok=True)
PREFIX="lean-4.33.1-linux/"
URL="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
MAX_SELECTED=850*1024*1024
BINARIES={"lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}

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
report["runtime"]=install()
emit("RUNTIME",report["runtime"])
bindir=RT/PREFIX/"bin";lean=str(bindir/"lean");checker=str(bindir/"leanchecker")
env=dict(os.environ,LEAN_PATH=str(PROJECT),LEAN_NUM_THREADS="2")
env["PATH"]=str(bindir)+os.pathsep+env.get("PATH","")
env.pop("LEAN_SYSROOT",None)
code,out,err=run("lean-version",[lean,"--version"],env,30)
require(code==0 and b"version 4.33.1" in out and b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in out,"wrong Lean release")
report["lean_version"]=out.decode().strip()

base_report={'registered_problem_solved':False,'official_checker_run':False,'session':'sess-20261210-0100-a62e','runtime':report['runtime'],'lean_version':report['lean_version'],'flags':FLAGS,'source_commit_dependencies':'393eb249cab8ef28e6d0aa4a20774e0e749eb6c2'}
FILES=[["SunPeelingCertificateA639","31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f","681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686",["SunPeelingCertificateA639.checkSegment_append","SunPeelingCertificateA639.peeling_verified","SunPeelingCertificateA639.table_sizes","SunPeelingCertificateA639.digit_budgets","SunPeelingCertificateA639.every_digit_has_spare","SunPeelingCertificateA639.exact_charge_total","SunPeelingCertificateA639.exact_period","SunPeelingCertificateA639.core_period","SunPeelingCertificateA639.all_table_moduli_divide","SunPeelingCertificateA639.core_moduli_divide","SunPeelingCertificateA639.exact_axis_lower_bounds","SunPeelingCertificateA639.core_budget_identity","SunPeelingCertificateA639.core_budget_strict","SunPeelingCertificateA639.exact_restoration_factor","SunPeelingCertificateA639.positive_bound"]],["SunDigitArithmeticGuardsA62e","d18dd9a3d23f3f0017f758c53963eab769462e5b","79f5cca71033b5609967ce1abbdfbd40b73d8b6827b380301bfd74a956660d1a",["SunDigitArithmeticDataA62e.stepGuard_sound","SunDigitArithmeticDataA62e.charged_row_guards","SunDigitArithmeticDataA62e.uncharged_row_divides","SunDigitArithmeticDataA62e.checkArithmetic_sound","SunDigitArithmeticDataA62e.checkArithmeticSegment_then"]],["SunDigitArithmeticStatesA62e","fc6bd90d69a6cff0c8fc9f38393f8abea41606bf","659e302cf4bf5870a8ac5d5301d5fa4947492d3535aefccc8fa1af2ff8089988",[]],["SunDigitArithmeticBlock00A62e","0d92651fd7538a943ac3ad0595f2bffa4aec811c","ff15cec37fc425fb98c1818c4aa589e029647c800adf104c3c72bc4d1ff4e173",["SunDigitArithmeticDataA62e.arithmetic_chunk0_verified","SunDigitArithmeticDataA62e.arithmetic_chunk1_verified","SunDigitArithmeticDataA62e.arithmetic_chunk2_verified","SunDigitArithmeticDataA62e.arithmetic_chunk3_verified","SunDigitArithmeticDataA62e.arithmetic_chunk4_verified"]],["SunDigitArithmeticBlock05A62e","7dcf11eaddc999c4b26b79ef905b2de6754313c4","0a570266a23901bfb1c5bdee2b8e3e645b58eeaf3c4b1b98a26c909f052d6f7f",["SunDigitArithmeticDataA62e.arithmetic_chunk5_verified","SunDigitArithmeticDataA62e.arithmetic_chunk6_verified","SunDigitArithmeticDataA62e.arithmetic_chunk7_verified","SunDigitArithmeticDataA62e.arithmetic_chunk8_verified","SunDigitArithmeticDataA62e.arithmetic_chunk9_verified"]],["SunDigitArithmeticBlock10A62e","28a2c60f59e8aa8e8ca457c3f14e04f240ef521a","d2bed675636ed82d55fd1ecdd604fe557d9b207fb5cacee73b816f83c74cf90c",["SunDigitArithmeticDataA62e.arithmetic_chunk10_verified","SunDigitArithmeticDataA62e.arithmetic_chunk11_verified","SunDigitArithmeticDataA62e.arithmetic_chunk12_verified","SunDigitArithmeticDataA62e.arithmetic_chunk13_verified","SunDigitArithmeticDataA62e.arithmetic_chunk14_verified"]],["SunDigitArithmeticBlock15A62e","6fab888cd1e782a8bdc4a3cdcbe3e49e5e8d580f","1618dead3113b6aee5a067e7e6086c3cc9a98e58ebdbc98c29357ede5db6f784",["SunDigitArithmeticDataA62e.arithmetic_chunk15_verified","SunDigitArithmeticDataA62e.arithmetic_chunk16_verified","SunDigitArithmeticDataA62e.arithmetic_chunk17_verified","SunDigitArithmeticDataA62e.arithmetic_chunk18_verified","SunDigitArithmeticDataA62e.arithmetic_chunk19_verified"]],["SunDigitArithmeticBlock20A62e","a26337873d2583e9189c28fe69bbd5ea44979b11","320c75ce14ad4dd81545d8e317fe828d69e1befa91ae40011f75fcfd5332398a",["SunDigitArithmeticDataA62e.arithmetic_chunk20_verified","SunDigitArithmeticDataA62e.arithmetic_chunk21_verified","SunDigitArithmeticDataA62e.arithmetic_chunk22_verified","SunDigitArithmeticDataA62e.arithmetic_chunk23_verified","SunDigitArithmeticDataA62e.arithmetic_chunk24_verified"]],["SunDigitArithmeticBlock25A62e","89f92561f3f18e72de14a8f5f45f0be431f93186","2b1aaca41c1ed1e9c60a64f7305c92b0527592ebae6e7cbad66436c00057bc9b",["SunDigitArithmeticDataA62e.arithmetic_chunk25_verified","SunDigitArithmeticDataA62e.arithmetic_chunk26_verified","SunDigitArithmeticDataA62e.arithmetic_chunk27_verified","SunDigitArithmeticDataA62e.arithmetic_chunk28_verified"]],["SunDigitArithmeticDataA62e","b9affbbd9bbd01a2739cfd0fcf2a12fb88455247","a88c55cb129e6269fed216455c01bc4afa2dabc374f5ad9e7694f3cef7130797",["SunDigitArithmeticDataA62e.arithmetic_verified","SunDigitArithmeticDataA62e.original_schedule_eligible"]]]
def checksplit():
 global report,logs
 report=dict(base_report,status="started",commands=[],sources=[],named_axioms={})
 report.pop('source_commit_dependencies')
 report.update(scope="split arithmetic including exact flat certificate, replay of each module against authentic imports",layout="split with locally irreducible checkers during terminal composition")
 logs={}
 try:
  for name,b,digest,decls in FILES:
   item=fetch(name,b,digest,len(decls))
   require([n.split('.')[-1] for n in item["theorems"]]==[n.split('.')[-1] for n in decls],"name mismatch")
   item["theorems"]=decls
   report["sources"].append(item)
   emit("BOUND",{"name":name,"bytes":item["bytes"]})
  for entry in report["sources"]:
   name=entry["module"]
   obj=PROJECT/(name+".olean")
   code,out,err=run(name+"-compile",[lean,*FLAGS,"-o",str(obj),name+".lean"],env,600)
   require(not code and not out and not err,"compile "+name)
   entry["olean_sha256"]=sha(obj.read_bytes());entry["olean_bytes"]=obj.stat().st_size
   code,out,err=run(name+"-kernel",[checker,"-v",name],env)
   require(not code and not err and "replaying "+name in out.decode().splitlines(),"replay "+name)
   require(sha(obj.read_bytes())==entry["olean_sha256"],"object changed")
   require(sha((PROJECT/(name+".lean")).read_bytes())==entry["sha256"],"source changed")
   if entry["theorems"]:
    audit="prelude\nimport "+name+"\n\n"+"".join("#check @_root_."+n+"\n#print axioms _root_."+n+"\n" for n in entry["theorems"])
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
   entry["status"]="accepted";emit("MODULE_ACCEPTED",{"module":name,"named_audits":len(entry["theorems"])})
  require(len(report["named_axioms"])==51 and len(report["sources"])==10,"incorrect final census")
  report["status"]="accepted"
 except Exception as exc:
  report["status"]="failed"
  report["exception"]=str(exc)
  print("FAIL",traceback.format_exc())
 finally:
  archive_report()
checksplit()

if report["status"] != "accepted": sys.exit(1)
