"""Check individual surviving 69-cell parity patterns against every original 278-cell progression."""
from pathlib import Path
import json,hashlib,subprocess,time
D=Path(__file__).resolve().parent;ns={'__file__':str(D/'prop69.py')};exec((D/'prop69.py').read_text().split('data={};')[0],ns)
source=json.loads((D/'single-four69.json').read_text())
solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
for key,v in source.items():
 if v['kind']!='open':continue
 s,t=map(int,key.split('_'));units=ns['fixed'](s,t);rows=ns['clauses']+[[l] for l in sorted(units,key=abs)]
 stem=D/('true69fixed-'+key);cnf=stem.with_suffix('.cnf');trace=stem.with_suffix('.lrat');log=stem.with_suffix('.log')
 cnf.write_text(f'p cnf 278 {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
 start=time.monotonic()
 try:
  with log.open('w') as out:y=subprocess.run([solver,'-c','25000','--lrat','--no-binary',str(cnf),str(trace)],stdout=out,stderr=subprocess.STDOUT,timeout=35)
  print(key,y.returncode,trace.stat().st_size,round(time.monotonic()-start,2),flush=True)
 except subprocess.TimeoutExpired:print(key,'timeout',round(time.monotonic()-start,2),flush=True)
