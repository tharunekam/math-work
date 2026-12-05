"""Try exact rank refinement by Cassels pairing on the first higher split specializations."""
import json,sys
from pathlib import Path
from special_fiber_rank import solve
root=Path(__file__).resolve().parent
for arg in sys.argv[1:]:
 seed,j=map(int,arg.split('-'));p=root/f'higher-rank-{seed}-{j}.json';r=json.loads((root/f'higher-descent-{seed}-{j}.json').read_text())
 if p.exists():continue
 try:
  out=solve(r['t'],r['s'],0,160);p.write_text(json.dumps(out,indent=1)+'\n');print(seed,j,out['lower'],out['upper'],len(out['points']),flush=True)
 except Exception as e:print(seed,j,str(e)[:200],flush=True)
