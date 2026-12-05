"""Compile one exact local interval refutation and stop at the first nonclean kernel object."""
from pathlib import Path
import json,subprocess,sys,time
for t in map(int,sys.argv[1:]):
 while not Path('Long69Rules.olean').exists():
  q=Path('Long69Rules-kernel.json')
  if q.exists() and json.loads(q.read_text())['exit']!=0:raise SystemExit('original rules failed')
  time.sleep(1)
 names=[x['name'] for x in json.loads(Path(f'long69-{t}-sources.json').read_text())['modules']]
 for j,m in enumerate(names):
  here=Path(m+'-kernel.json')
  if here.exists() and json.loads(here.read_text())['exit']==0:continue
  with Path(m+'.driver.log').open('w') as f:subprocess.run([sys.executable,'check_core.py',m],stdout=f,check=True)
  v=json.loads(here.read_text())
  if any(w in v['stdout'] for w in ['sorryAx','warning:','error:','Lean.ofReduceBool']):raise SystemExit(m+' dirty')
  print(t,j+1,len(names),v['elapsed'],v['peak_kib'],flush=True)
