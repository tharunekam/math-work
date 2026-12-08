"""Replay consecutive rows starting at the saved cursor; preserve every result."""
import hashlib,json,os,subprocess,sys,time
from pathlib import Path
import sympy
worker=Path('research/math-fleet/workers/w9061612')
stock=Path('research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899/resume_20261205/guarded_256_33/audit_256.py')
out=Path('case-results');out.mkdir(exist_ok=True)
start=time.monotonic()
request=json.loads((worker/'cp85/request.json').read_text())
cursor=int(request['begin_at'])
assert 1<=cursor<=326
summary={'source_commit':os.environ['GITHUB_SHA'],'python':sys.version,'sympy':sympy.__version__,'starting_case':cursor,'verified':[],'next_case':cursor}
def persist():
 (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
persist()
for n in range(cursor,327):
 if time.monotonic()-start>45*60:
  summary['status']='time_budget_reached';persist();break
 args=[sys.executable,str(worker/'cp90/verify.py'),str(worker/'cp84/pair346_rank_output.txt'),str(n),str(worker/'cp84/verify_rank.py'),str(stock),str(worker/'cp43/verify_unary.py'),str(worker/'cp54/verify_ternary.py'),str(worker/'cp71/verify_flexible_anchors.py'),str(worker/'cp51/verify_word.py')]
 print(f'Checking case {n}',flush=True)
 try:
  p=subprocess.run(args,capture_output=True,timeout=180)
 except subprocess.TimeoutExpired:
  summary.update(status='case_timed_out',next_case=n);persist();break
 if p.returncode:
  (out/f'{n:03}.stderr.txt').write_bytes(p.stderr)
  summary.update(status='checker_failed',next_case=n,exit_code=p.returncode);persist()
  print(p.stderr.decode(errors='replace'),flush=True);sys.exit(p.returncode)
 result=json.loads(p.stdout);assert result['position']==n
 (out/f'{n:03}.json').write_bytes(p.stdout)
 if not result['excluded']:
  summary.update(status='mathematical_residual',next_case=n,surviving_ranks=result['surviving_ranks']);persist()
  print(json.dumps({'case':n,'surviving_ranks':result['surviving_ranks']}),flush=True);break
 summary['verified'].append({'case':n,'word':result['word'],'sha256':hashlib.sha256(p.stdout).hexdigest()})
 summary['next_case']=n+1;persist();print(f'Excluded case {n}',flush=True)
else:
 summary['status']='partition_complete';persist()
