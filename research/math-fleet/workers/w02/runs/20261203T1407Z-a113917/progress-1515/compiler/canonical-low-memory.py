"""Retry the unchanged guarded unit with two Lean workers, recording resource samples."""
from pathlib import Path
from datetime import datetime,timezone
from hashlib import sha256
import json, os, re, signal, subprocess as s, sys,time
w=Path(__file__).resolve().parent;rt=Path('/workspace/scratch/993f2fea07fd/lean-env');fc=rt/'fc';base=w/'local-imports';guard=w/'GuardedCanonical.lean';proof=w/'oeis-a113917.R1.H2.R1.H1.lean';first=json.loads((w/'canonical-full-receipt.json').read_text());assert sha256(guard.read_bytes()).hexdigest()==first['guarded_sha256'] and sha256(proof.read_bytes()).hexdigest()==first['candidate_sha256'];env=dict(os.environ,LEAN_PATH=':'.join(str(q) for q in [fc/'.lake/build/lib/lean',base,*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]));now=lambda:datetime.now(timezone.utc).isoformat(timespec='seconds');cmd=[str(rt/'lean-4.33.1-linux/bin/lean'),'-j2',str(guard)];log=w/'canonical-j2.log';rfile=w/'canonical-j2-receipt.json';metrics=w/'canonical-j2-resources.jsonl';result={k:first[k] for k in ('candidate_sha256','guarded_sha256','input_hashes')};result.update({'start':now(),'argv':cmd,'mode':'direct Lean kernel and axiom print with two compiler workers'});rfile.write_text(json.dumps(result,indent=2)+'\n');start=time.monotonic();kill=None;maxrss=0
with log.open('wb') as f,metrics.open('w') as profile:
 p=s.Popen(cmd,cwd=base,env=env,stdout=f,stderr=f)
 while p.poll() is None:
  dt=time.monotonic()-start
  try:
   d=(Path('/proc')/str(p.pid)/'status').read_text(); row={k:int(m[1]) for k in ('VmRSS','VmHWM','Threads') if (m:=re.search('^'+k+r':\s*(\d+)',d,re.M))};maxrss=max(maxrss,row.get('VmHWM',0));row.update({'elapsed':round(dt,1),'utc':now()});profile.write(json.dumps(row)+'\n');profile.flush()
  except OSError: pass
  if dt>=1800:
   kill='timeout';p.terminate()
   try:p.wait(timeout=5)
   except s.TimeoutExpired:p.kill();p.wait()
   break
  try:p.wait(timeout=10)
  except s.TimeoutExpired:pass
text=log.read_text();m=re.search(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]",text);axioms=set(x.strip() for x in m[1].split(',')) if m else set();ok=p.returncode==0 and (bool(m) and axioms<={'Classical.choice','propext','Quot.sound'} or 'does not depend on any axioms' in text);result.update({'end':now(),'elapsed_seconds':round(time.monotonic()-start,3),'lean_exit':p.returncode,'termination':kill,'peak_observed_rss_kib':maxrss,'axioms':sorted(axioms),'guard_and_axiom_check_passed':ok,'log_sha256':sha256(log.read_bytes()).hexdigest()});rfile.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));sys.exit(0 if ok else p.returncode or 1)
