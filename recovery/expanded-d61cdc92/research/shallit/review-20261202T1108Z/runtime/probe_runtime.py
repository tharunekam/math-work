#!/usr/bin/env python3
"""One bounded import-only probe; all dependencies mounted read-only."""
import datetime, fcntl, hashlib, json, os, pathlib, signal, subprocess, time
OUT=pathlib.Path('/dev/shm/shallit-7200-complementary-review/runtime')
RUNTIME=pathlib.Path('/workspace/scratch/5785793eef56/lean-runtime')
LEAN=RUNTIME/'lean-4.33.1-linux/bin/lean'
FC=RUNTIME/'formal-conjectures'
PACKAGES=FC/'.lake/packages'
SOURCE=OUT/'ImportOnly.lean'
SOURCE.write_text('import Mathlib.Data.Rat.Defs\n#check Rat\n')
LEAN_PATH=':'.join(str(p) for p in sorted(PACKAGES.glob('*/.lake/build/lib/lean')))
env=dict(os.environ,GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0')
def git_head(p):
 return subprocess.check_output(['git','--no-optional-locks','-C',str(p),'rev-parse','HEAD'],env=env,text=True).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def meminfo():
 d={}
 for line in pathlib.Path('/proc/meminfo').read_text().splitlines():
  k,v=line.split(':',1)
  if k in ('MemTotal','MemAvailable','MemFree','Cached','SwapTotal','SwapFree'):d[k]=v.strip()
 return d
pins={'formal_conjectures':git_head(FC),'mathlib':git_head(PACKAGES/'mathlib')}
version=subprocess.check_output([str(LEAN),'--version'],text=True).strip()
assert pins=={'formal_conjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474'}
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
report={'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'probe_scope':'Import Mathlib.Data.Rat.Defs only, then print Rat type; no original proof or Definitions compilation.','source_sha256':sha(SOURCE),'pins':pins,'compiler_version':version,'lean_path':LEAN_PATH,'read_only_dependencies':True,'network_calls':False,'new_builds_or_downloads':False,'probe_count':0,'probe_time_budget_seconds':28,'initial_memory':meminfo(),'observations':[]}
report['selected_cache_artifacts']={}
for rel in ('Mathlib/Data/Rat/Defs.olean','Mathlib/Data/Rat/Defs.olean.private','Mathlib/Data/Rat/Defs.olean.server','Mathlib/Init.olean'):
 p=PACKAGES/'mathlib/.lake/build/lib/lean'/rel
 report['selected_cache_artifacts'][rel]={'bytes':p.stat().st_size,'sha256':sha(p),'header_version_matches':b'4.33.1' in p.read_bytes()[:96] and b'819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in p.read_bytes()[:96]}
locks=[]
for name in (RUNTIME/'runtime.lock',pathlib.Path('/tmp/math-fresh-8d35-yhb1brft/verification.lock')):
 f=name.open('rb')
 try:fcntl.flock(f.fileno(),fcntl.LOCK_SH|fcntl.LOCK_NB)
 except BlockingIOError:
  report.update(status='deferred_shared_runtime_busy',blocking_lock=str(name),exit_code=75)
  (OUT/'import-probe.json').write_text(json.dumps(report,indent=2)+'\n')
  print(json.dumps({'status':report['status'],'blocking_lock':str(name)},indent=2))
  raise SystemExit(75)
 locks.append(f)
command=['bwrap','--die-with-parent','--ro-bind','/','/','--dev-bind','/dev','/dev','--proc','/proc','--ro-bind',str(OUT),str(OUT),'--chdir',str(OUT),'--setenv','LEAN_PATH',LEAN_PATH,'--setenv','LEAN_NUM_THREADS','2',str(LEAN),str(SOURCE)]
report['command']=command
report['shared_locks']=[str(RUNTIME/'runtime.lock'),'/tmp/math-fresh-8d35-yhb1brft/verification.lock']
start=time.monotonic()
with (OUT/'import-probe.stdout').open('wb') as stdout,(OUT/'import-probe.stderr').open('wb') as stderr:
 p=subprocess.Popen(command,stdout=stdout,stderr=stderr,start_new_session=True)
 report['probe_count']=1
 report['pid']=p.pid
 sample_at=[0.5,2,5,10,20,27]
 def snapshot():
  rows=[]
  for entry in pathlib.Path('/proc').iterdir():
   if not entry.name.isdigit():continue
   try:
    stat=entry.joinpath('stat').read_text().rsplit(')',1)[1].split()
    if int(stat[2])!=p.pid:continue
    fields={a:b.strip() for l in entry.joinpath('status').read_text().splitlines() if ':' in l for a,b in [l.split(':',1)]}
    io={a:b.strip() for l in entry.joinpath('io').read_text().splitlines() if ':' in l for a,b in [l.split(':',1)]}
    maps=entry.joinpath('maps').read_text().splitlines()
    olean=sorted({l.split()[-1] for l in maps if '.olean' in l})
    ir=sorted({l.split()[-1] for l in maps if l.split()[-1].endswith('.ir')})
    rows.append({'pid':int(entry.name),'name':fields.get('Name'),'state':fields.get('State'),'rss':fields.get('VmRSS'),'vm_peak':fields.get('VmPeak'),'threads':fields.get('Threads'),'cpu_ticks_user':stat[11],'cpu_ticks_system':stat[12],'wait_channel':entry.joinpath('wchan').read_text().strip(),'io':io,'mapped_olean_count':len(olean),'mapped_ir_count':len(ir),'mapped_olean_sample':olean[-8:]})
   except (FileNotFoundError,PermissionError,ProcessLookupError):pass
  report['observations'].append({'elapsed_seconds':round(time.monotonic()-start,3),'memory':meminfo(),'processes':rows})
 timed_out=False
 try:
  while p.poll() is None:
   elapsed=time.monotonic()-start
   if sample_at and elapsed>=sample_at[0]:
    snapshot();sample_at.pop(0)
   if elapsed>=28:
    timed_out=True
    os.killpg(p.pid,signal.SIGKILL)
    break
   time.sleep(0.05)
  p.wait(timeout=1)
 finally:
  if p.poll() is None:
   os.killpg(p.pid,signal.SIGKILL)
   p.wait(timeout=1)
report.update(completed_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),elapsed_seconds=round(time.monotonic()-start,3),exit_code=p.returncode,timed_out=timed_out,status='timed_out' if timed_out else ('import_succeeded' if p.returncode==0 else 'import_failed'),final_memory=meminfo())
report['stdout']=(OUT/'import-probe.stdout').read_text(errors='replace')
report['stderr']=(OUT/'import-probe.stderr').read_text(errors='replace')
report['full_proof_verified']=False
report['official_checked']=False
(OUT/'import-probe.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','elapsed_seconds','exit_code','timed_out','stdout','stderr','initial_memory','final_memory']},indent=2))
for sample in report['observations']:
 print(json.dumps({'elapsed_seconds':sample['elapsed_seconds'],'processes':[{k:v for k,v in row.items() if k!='mapped_olean_sample'} for row in sample['processes']]},indent=2))
