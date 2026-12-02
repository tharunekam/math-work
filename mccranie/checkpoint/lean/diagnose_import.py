from pathlib import Path
from subprocess import Popen
import json, os, signal, time
root=Path('/dev/shm/a160577cb973/mccranie/lean'); prev=json.loads((root/'Published325-run.json').read_text()); binary=prev['command'][-4];env=dict(os.environ,LEAN_PATH=prev['input_lean_path'],TMPDIR=str(root));start=time.monotonic();rows=[]; limit=24
with (root/'DiagnoseImport.log').open('w') as f:
 with Popen([binary,'-j1',str(root/'DiagnoseImport.lean')],env=env,cwd=root,stdout=f,stderr=f) as child:
  proc=Path('/proc')/str(child.pid)
  while child.poll() is None and time.monotonic()-start<limit:
   time.sleep(2)
   if child.poll() is not None:break
   try:
    st=proc.joinpath('stat').read_text().split();rc=dict(x.split(':',1) for x in proc.joinpath('io').read_text().splitlines());s=dict(x.split(':',1) for x in proc.joinpath('status').read_text().splitlines());maps=proc.joinpath('maps').read_text().splitlines();paths=[x.split(maxsplit=5)[-1] for x in maps if '.olean' in x]; libs=sorted(set(x for x in paths));tasks=[(t/'wchan').read_text().strip() for t in proc.joinpath('task').iterdir()];mem=dict(x.split(':',1) for x in Path('/proc/meminfo').read_text().splitlines());rows.append(dict(seconds=round(time.monotonic()-start,2),minflt=int(st[9]),majflt=int(st[11]),cpu_user_ticks=int(st[13]),cpu_system_ticks=int(st[14]),read_bytes=int(rc['read_bytes']),rchar=int(rc['rchar']),vmRSS=s['VmRSS'].strip(),vmFile=s['RssFile'].strip(),mapped_olean_files=len(libs),first_three_mathlib_example_paths=[x[x.rfind('Mathlib/'):] for x in libs if 'Mathlib/' in x][:3],thread_wait=tasks,memavailable=mem['MemAvailable'].strip()))
   except OSError as e:rows.append(dict(seconds=round(time.monotonic()-start,2),observation_error=str(e)))
  if child.poll() is None:child.terminate();timedout=True
  else:timedout=False
  try:child.wait(2)
  except Exception:child.kill();child.wait()
report=dict(samples=rows,elapsed=round(time.monotonic()-start,2),timed_out=timedout,exit=child.returncode,ticks_per_second=os.sysconf('SC_CLK_TCK'),strace='unavailable: own-process PTRACE_TRACEME denied',command=[binary,'-j1','DiagnoseImport.lean']);(root/'DiagnoseImport.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps([rows[0],rows[-1]],indent=1) if rows else '-');print(report['elapsed'],report['exit'],timedout);print((root/'DiagnoseImport.log').read_text()[:500])
