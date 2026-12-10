import base64, hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, time, traceback, urllib.request, zipfile
from pathlib import Path


REPO=Path.cwd().resolve()
BASE=REPO/"single-results"
BASE.mkdir(parents=True,exist_ok=True)
RT=Path(os.environ["RUNNER_TEMP"])
PROJECT=BASE/"project"; PROJECT.mkdir(exist_ok=True)
PREFIX="lean-4.33.1-linux/"
URL="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
MAX_SELECTED=850*1024*1024
BINARIES={"lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
FILES=[["SunPeelingCertificateA639","31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f","681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686",15],["SunDigitArithmeticDataA62e","4d2f99fac712c95876a703cf44c3f33aaebe4570","6ad27fdd2acc2ff0f083f898f6bd6f8551704d17a6dd73401419650ddfb36137",7]]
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

def fetch(name,blob,expected,num):
 rel=("lemmas/" if name=="SunPeelingCertificateA639" else "verification/pointwise-representability/session-a62e/arithmetic-single/")+name+".lean"
 b=(REPO/rel).read_bytes()
 require(b==subprocess.check_output(["git","show",os.environ["GITHUB_SHA"]+":"+rel],cwd=REPO),"working tree mismatch")
 code=strip_comments_strings(b.decode())
 require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|partial|native_decide|run_tac|implemented_by|initialize|elab|macro|syntax|extern|skipKernelTC|trustCompiler)\b",code),"unsafe source token")
 require(not re.search(r"\bset_option\s+(?:warningAsError|Elab\.async|autoImplicit|relaxedAutoImplicit)\b",code),"source overrides strict flags")
 require(gitsha(b)==blob and sha(b)==expected,"frozen source mismatch: "+name)
 path=PROJECT/(name+".lean");path.write_bytes(b)
 require(path.read_bytes()==b,"source write mismatch")
 names=[name+"."+s for s in re.findall(r"^theorem (\w+)",b.decode(),re.M)]
 require(len(names)==num,(name,len(names),num))
 private=re.findall(r"^private theorem (\w+)",code,re.M)
 want=["chunk"+str(i)+"_verified" for i in range(29)] if name=="SunPeelingCertificateA639" else ["arithmetic_chunk"+str(i)+"_verified" for i in range(29)]+["arithmetic_terminal_verified"]
 require(private==want,"private theorem census mismatch")
 return {"module":name,"git_blob":blob,"sha256":expected,"bytes":len(b),"theorems":names,"private_theorems":private}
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
report={"status":"started","session":"sess-20261210-0100-a62e","method":"hash-authenticated complete official Lean release, strict Init-only arithmetic closure",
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
 emit("ARITHMETIC_RECEIPT",report)
try:
 for item in FILES:
  record=fetch(*item);report["sources"].append(record)
  emit("SOURCE",{"module":record["module"],"bytes":record["bytes"],"git_blob":record["git_blob"]})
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
 for entry in report["sources"]:
  name=entry["module"]
  obj=PROJECT/(name+".olean")
  code,out,err=run(name+"-compile",[lean,*FLAGS,"-o",str(obj),name+".lean"],env)
  if code!=0 or out or err:
   entry["status"]="compiler_failed_or_noisy"
   break
  entry["olean_sha256"]=sha(obj.read_bytes());entry["olean_bytes"]=obj.stat().st_size
  audit="prelude\nimport "+name+"\n\n"+"".join("#check @_root_."+n+"\n#print axioms _root_."+n+"\n" for n in entry["theorems"])
  auditname="Audit"+name+".lean";(PROJECT/auditname).write_text(audit)
  logs[auditname]=audit.encode()
  code,out,err=run(name+"-axioms",[lean,*FLAGS,auditname],env,120)
  if code!=0 or err:
   entry["status"]="axiom_audit_failed";break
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

if report["status"]!="accepted" or len(report["named_axioms"])!=22:
 sys.exit(1)
