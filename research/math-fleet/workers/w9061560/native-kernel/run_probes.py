"""Run original Lean 4.33.1 on standalone literal equations from the Green proofs."""
import datetime,hashlib,json,os,subprocess,sys,time,resource
from pathlib import Path
D=Path(__file__).resolve().parent; env=dict(os.environ,LEAN_PATH=str(D))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
o=D/'kernel-receipts';o.mkdir(exist_ok=True)
lean=D/'runtime/bin/lean'
for marker in sys.argv[1:]:
 file=D/(marker+'.lean');start=time.monotonic();ts=datetime.datetime.now(datetime.timezone.utc).isoformat()
 cmd=[str(lean)]+(['-j'+os.environ['GREEN_LEAN_THREADS']] if os.environ.get('GREEN_LEAN_THREADS') else [])+['-o',marker+'.olean',file.name]
 prior=resource.getrusage(resource.RUSAGE_CHILDREN)
 proc=subprocess.Popen(cmd,env=env,cwd=D,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 peak=0
 while proc.poll() is None:
  try:
   for line in Path(f'/proc/{proc.pid}/status').read_text().splitlines():
    if line.startswith('VmHWM:'):peak=max(peak,int(line.split()[1]))
  except FileNotFoundError:pass
  if time.monotonic()-start>int(os.environ.get('GREEN_PROBE_SECONDS',180)):proc.kill();break
  time.sleep(.1)
 stdout,stderr=proc.communicate()
 proc=subprocess.CompletedProcess(cmd,proc.returncode,stdout,stderr)
 (o/(marker+'.rss')).write_text(str(peak)+'\n')
 for name,data in [('stdout',proc.stdout),('stderr',proc.stderr)]: (o/(marker+'.'+name)).write_bytes(data)
 after=resource.getrusage(resource.RUSAGE_CHILDREN)
 rec=dict(cpu_user_seconds=round(after.ru_utime-prior.ru_utime,4),cpu_system_seconds=round(after.ru_stime-prior.ru_stime,4),utc=ts,command=cmd,working_directory=str(D),lean_version=subprocess.check_output([lean,'--version'],text=True).strip(),lean_binary_sha256=digest(lean),verifier_sha256=digest(D/'Verifier.lean'),verifier_olean_sha256=digest(D/'Verifier.olean'),source_sha256=digest(file),time_seconds=round(time.monotonic()-start,3),status=proc.returncode,stdout=proc.stdout.decode(),stderr=proc.stderr.decode(),max_rss_kb=(o/(marker+'.rss')).read_text().strip())
 if proc.returncode==0:rec['olean_sha256']=digest(D/(marker+'.olean'))
 (o/(marker+'.json')).write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n')
 print(marker,rec['status'],rec['time_seconds'],rec['max_rss_kb'],rec['stdout'][:300],rec['stderr'][:120],flush=True)
 if proc.returncode:raise SystemExit(1)
