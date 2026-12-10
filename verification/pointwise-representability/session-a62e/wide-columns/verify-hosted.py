import base64, hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, time, traceback, urllib.request, zipfile
from pathlib import Path


REPO=Path.cwd().resolve()
BASE=REPO/"wide-results"
BASE.mkdir(parents=True,exist_ok=True)
RT=Path(os.environ["RUNNER_TEMP"])
PROJECT=BASE/"project"; PROJECT.mkdir(exist_ok=True)
PREFIX="lean-4.33.1-linux/"
URL="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
MAX_SELECTED=850*1024*1024
BINARIES={"lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
DEPS=[["PrimitiveOrderStep","fe959b326443952305311bcb8e18db9ff9e98589"],["SunGlobalOffsetInjection","6ed20806de1fd8fb9180163f104589c9045148ea"],["SunSieveCapacity","d5a2a454b078aca56f7edc769b929923babef51f"],["SunSieveWindows","d4e0c251e8e6bee833b93343e5ede42f9a966523"],["SunParitySieveCell","f7424bccfea611ed001d7f9fcb81f791bae848fd"],["SunParitySieveCount","cfd74f3439ee47f6d2251f5c50b3e8ff667cfd6f"],["SunThreeColumnsA639","94583576b3ab80f5ae834238effc0b4e64af036f"],["SunRepeatedPeriodsA62e","49451bf928f983fbb6e5105267e46049ac5a09b5"]]
CANDIDATE="c563b82ec0b7e38328ecfa90ca81ab0a71834cd2"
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
def strip_comments_strings(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i): depth, i = depth + 1, i + 2
            elif text.startswith("-/", i): depth, i = depth - 1, i + 2
            else:
                if text[i] == "\n": out.append("\n")
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            out.append(" ")
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            out.append(" ")
        elif text[i] == '"':
            i, closed = i + 1, False
            while i < len(text):
                if text[i] == "\\": i += 2
                elif text[i] == '"':
                    i, closed = i + 1, True
                    break
                else:
                    if text[i] == "\n": out.append("\n")
                    i += 1
            require(closed, "unterminated string")
            out.append(" ")
        else:
            out.append(text[i]); i += 1
    require(depth == 0, "unterminated comment")
    return "".join(out)

def install():
 archive=RT/"lean-4.33.1-linux.tar.zst"
 subprocess.run(["curl","-fsSL","--retry","3","--max-time","600","-o",str(archive),URL],check=True)
 digest=hashlib.sha256()
 with archive.open("rb") as f:
  while chunk:=f.read(1024*1024):digest.update(chunk)
 require(archive.stat().st_size==570405234 and digest.hexdigest()==ARCHIVE,"release digest mismatch")
 subprocess.run(["tar","--zstd","-xf",str(archive),"-C",str(RT)],check=True)
 archive.unlink()
 for name,expected in BINARIES.items():
  require(sha((RT/PREFIX/"bin"/name).read_bytes())==expected,"binary digest "+name)
 return {"source_url":URL,"release_sha256":ARCHIVE,"archive_bytes":570405234,"binary_sha256":BINARIES,
   "all_archive_bytes_hashed_before_execution":True}
report={"status":"started","session":"sess-20261210-0100-a62e","method":"hash-authenticated complete official Lean release, strict Init-only wide columns closure",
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
 (BASE/"receipt.json").write_bytes(data)
 (BASE/"native-packet.zip").write_bytes(f.getvalue())
 emit("WIDE_RECEIPT",report)
require(subprocess.check_output(["git","rev-parse","HEAD"],cwd=REPO).decode().strip()==os.environ["GITHUB_SHA"],"wrong source commit")
report["source_commit"]=os.environ["GITHUB_SHA"]
report["run_id"]=os.environ["GITHUB_RUN_ID"]
report["verifier_sha256"]=sha(Path(__file__).read_bytes())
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
report.update(flags=FLAGS)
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
  name="SunWideColumnsA62e"
  require(len(report["sources"])==8 and all(m["status"]=="compiled_and_replayed" for m in report["sources"]),"missing dependency checks")
  require(gitsha(c.encode())==b,"source mismatch")
  require(c.encode()==subprocess.check_output(["git","show",report["source_commit"]+":lemmas/"+name+".lean"],cwd=REPO),"checkout drift")
  require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|skipKernelTC|trustCompiler)\b",strip_comments_strings(c)),"unexpected code")
  (PROJECT/"lemmas"/(name+".lean")).write_text(c)
  buildone(name,b,c,True)
  entry=report["sources"][-1]
  entry["theorems"]=[name+"."+x for x in re.findall(r"^theorem (\w+)",c,re.M)]
  require(len(entry["theorems"])==6,"census")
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

verify_own(Path("lemmas/SunWideColumnsA62e.lean").read_bytes().decode(),CANDIDATE)
if report["status"]!="accepted":sys.exit(1)
