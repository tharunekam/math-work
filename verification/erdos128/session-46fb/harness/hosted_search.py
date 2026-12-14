#!/usr/bin/env python3
"""Exact-D2 hosted search with bounded blocks, independent audits and Git checkpoints."""
from pathlib import Path
from datetime import datetime,timezone
import sys,os,subprocess,json,hashlib,gzip,tarfile,io,shutil,signal,time,resource
sys.path.insert(0,str(Path(__file__).resolve().parent))
from remote_publish import git,publish,PREFIX,SESSION
SOURCE="a6d9daa99de5af087e54d3150554a22c61f1f648"
SOURCES={
 "search/sos/recursive_complete.py":"54db52632c46cde49c7cc4cd5e729f005141def4f8e9fa8ec4dd9228dcfccd30",
 "search/sos/recursive_sos.py":"795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
 "search/sos/complete_candidates.py":"c6f49ee0a0f6f31ecacd137bc56384a8d1e5f1e03a157d5febb0a8fb38862189",
 "inputs/rlt_search.py":"a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
 "inputs/verify.py":"28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667"}
def sha(b):return hashlib.sha256(b).hexdigest()
def utc():return datetime.now(timezone.utc).isoformat()
def write(p,v):p.write_text(json.dumps(v,sort_keys=True,indent=2)+"\n")
def run(cmd,cwd,timeout=600):
 p=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=timeout)
 if p.returncode:raise RuntimeError("command failed: "+repr(cmd[:3])+" "+p.stderr.decode(errors="replace")[-2000:])
 return p.stdout
def archive(source,dest):
 with dest.open("wb") as f:
  with gzip.GzipFile(fileobj=f,mode="wb",filename="",mtime=0) as gz:
   with tarfile.open(fileobj=gz,mode="w") as tar:
    for p in sorted(source.rglob("*")):
     if p.is_file():
      data=p.read_bytes();info=tarfile.TarInfo(str(p.relative_to(source.parent)))
      info.size=len(data);info.mtime=0;info.uid=info.gid=0;info.uname=info.gname="";info.mode=0o644
      tar.addfile(info,io.BytesIO(data))
def main():
 import argparse
 parser=argparse.ArgumentParser();parser.add_argument("--repository",type=Path,required=True);args=parser.parse_args()
 assert os.environ.get("GITHUB_ACTIONS")=="true"
 repo=args.repository.resolve();control=os.environ["GITHUB_SHA"];runid=os.environ["GITHUB_RUN_ID"]
 work=Path(os.environ["RUNNER_TEMP"])/("e12846fb-search-"+runid);work.mkdir()
 checker_dir=work/"independent/exact-sos";checker_dir.mkdir(parents=True)
 mirrors=checker_dir/"source-snapshot";mirrors.mkdir()
 git(repo,"fetch","--filter=blob:none","--depth=1","--no-tags","origin",SOURCE)
 for relative,expected in SOURCES.items():
  data=git(repo,"show",SOURCE+":"+PREFIX+"/"+relative).stdout
  assert sha(data)==expected,relative
  p=work/relative;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
  (mirrors/p.name).write_bytes(data)
 checker=checker_dir/"verify_d2_sos.py"
 data=git(repo,"show",control+":"+PREFIX+"/independent/exact-sos/verify_d2_sos.py").stdout
 assert sha(data)=="2f126b2be3d590a544f4080c63866a77f21fd2a4a42039fbc93e94005c40bb9a"
 checker.write_bytes(data)
 venv=work/"venv";run(["python3","-m","venv",str(venv)],work)
 py=venv/"bin/python"
 print("Preparing pinned numerical dependencies",flush=True)
 run([str(py),"-m","pip","install","numpy==2.1.3","scipy==1.15.3","sympy==1.13.3"],work,1200)
 versions=run([str(py),"-m","pip","freeze"],work).decode()
 smoke=("import sys; sys.path.insert(0,"+repr(str(work/"search/sos"))+"); "
  "from scipy.optimize._highspy._core import _Highs; _Highs(); "
  "import complete_candidates as c; e=c.Engine(c.args.alpha); "
  "q=e.opt(c.np.zeros(c.n)); assert q is not None; print('PINNED_ENGINE_SMOKE_OK')")
 smoke_cmd=[str(py),"-c",smoke,"--mask","24575","--heavy","0,1,2,3,4,5,6,7",
  "--alpha","2/5","--order","0,5","--node-limit","1","--output",str(work/"smoke.json")]
 smoke_output=run(smoke_cmd,work,180).decode()
 combined=work/"combined-nodes";combined.mkdir()
 saved=repo/PREFIX/"hosted-search"/runid;saved.mkdir(parents=True)
 write(saved/"source-bindings.json",{"session_id":SESSION,"search_source_commit":SOURCE,"sources":SOURCES,
  "verifier_sha256":sha(data),"packages":versions,"control_commit":control,"engine_smoke_command":smoke_cmd,"engine_smoke_stdout":smoke_output,"Lean_acceptance":False})
 previous=0
 for block,budget in enumerate((200,400,600,800,1100,1500,2000,2600),1):
  output=work/"search"/("block-"+str(block)+".json");log=saved/("block-"+str(block)+".log")
  env=os.environ.copy();env.update(PYTHONDONTWRITEBYTECODE="1",OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",
   E128_D2_SPLIT_MODE="dual-capacity",E128_D2_RESUME=str(combined),E128_D2_MAX_DEPTH="64")
  cmd=[str(py),str(work/"search/sos/recursive_sos.py"),"--mask","24575","--heavy","0,1,2,3,4,5,6,7",
   "--alpha","2/5","--order","0,5","--node-limit",str(budget),"--output",str(output)]
  start=utc();clock=time.monotonic();timedout=False
  print("Starting bounded D2 block"+str(block)+" budget"+str(budget),flush=True)
  with log.open("wb") as stream:
   proc=subprocess.Popen(cmd,cwd=work,env=env,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
   try:code=proc.wait(timeout=1200)
   except subprocess.TimeoutExpired:
    timedout=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
  write(saved/("block-"+str(block)+"-process.json"),{"command":cmd,"started_at_utc":start,"ended_at_utc":utc(),
   "elapsed":time.monotonic()-clock,"returncode":code,"timed_out":timedout,"budget":budget,
   "maximum_children_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,"Lean_acceptance":False})
  nodes=output.parent/(output.stem+"-nodes")
  quarantined=[]
  for p in nodes.glob("*.json"):
   raw=p.read_bytes()
   try:json.loads(raw)
   except (json.JSONDecodeError,UnicodeDecodeError) as error:
    bad=saved/("block-"+str(block)+"-"+p.name+".partial");bad.write_bytes(raw)
    quarantined.append({"name":p.name,"bytes":len(raw),"sha256":sha(raw),"reason":str(error)})
    continue
   target=combined/p.name
   if target.exists() and target.read_bytes()!=raw:raise ValueError("conflicting cache record "+p.name)
   target.write_bytes(raw)
  write(saved/("block-"+str(block)+"-quarantined.json"),quarantined)
  snapshot=checker_dir/("block-"+str(block)+"-snapshot")
  run([str(py),str(checker),"snapshot","--nodes",str(combined),"--output-directory",str(snapshot)],work)
  audit=checker_dir/("block-"+str(block)+"-audit.json")
  run([str(py),str(checker),"check","--snapshot",str(snapshot/"snapshot.json"),"--output",str(audit)],work)
  report=json.loads(audit.read_bytes());shutil.copyfile(audit,saved/audit.name)
  archive(snapshot,saved/("block-"+str(block)+"-snapshot.tar.gz"))
  if output.exists():
   full=checker_dir/("block-"+str(block)+"-full-audit.json")
   run([str(py),str(checker),"check","--packet",str(output),"--expected-sha256",sha(output.read_bytes()),
    "--require-complete","--output",str(full)],work)
   shutil.copyfile(output,saved/"complete-oriented-q-packet.json")
   shutil.copyfile(full,saved/"complete-oriented-exact-audit.json")
  count=len(list(combined.glob("*.json")))
  summary={"block":block,"record_count":count,"totals":report["totals"],"open_frontier":report["open_frontier_count"],
   "full_oriented_packet":output.exists(),"Lean_acceptance":False,"d2_proved":False}
  write(saved/("block-"+str(block)+"-summary.json"),summary)
  publish(repo,[str(p.relative_to(repo)) for p in saved.iterdir() if p.is_file()],
   "checkpoint: exact hosted D2 cells block"+str(block))
  print("D2_BLOCK_RESULT "+json.dumps(summary,sort_keys=True),flush=True)
  if output.exists() or count==previous:break
  previous=count
 print("D2_HOSTED_SEARCH_ENDED",flush=True)
if __name__=="__main__":main()
