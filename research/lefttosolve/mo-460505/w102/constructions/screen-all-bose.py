"""Check all Bose quasigroups on nine rows from K10 one-factorizations with distinguished vertex."""
from collections import Counter
from collections.abc import Iterable
from itertools import combinations
from pathlib import Path
import json,runpy,hashlib
root=Path(__file__).parent
four=runpy.run_path(str(root.parent/'symmetry'/'c11'/'stabilized_four_rows.py'))
sq=runpy.run_path(str(root/'symmetric-square.py'))
catalogue=(root/'k10-factorizations.txt').read_text().splitlines()
assert len(catalogue)==396
out=[];counts=Counter()
for n,row in enumerate(catalogue):
 fac=[[(int(t[j]),int(t[j+1]))for j in range(0,len(t),2)] for t in row.split()]
 assert len(fac)==9 and all(sorted([v for e in f for v in e])==list(range(10)) for f in fac)
 assert len({tuple(sorted(e)) for f in fac for e in f})==45
 for inf in range(10):
  rename={x:i for i,x in enumerate(sorted(set(range(10))-{inf}))}
  triples=[]
  for f in fac:
   h,=([a if b==inf else b for a,b in f if a==inf or b==inf])
   for a,b in f:
    if inf not in (a,b):triples.append((rename[a],rename[b],rename[h]))
  assert len(triples)==36
  mode=None;example=None
  if len({tuple(sorted(T))for T in triples})<36:mode='repeated_projected_block'
  else:
   defects=four['four_row_obstructions'](four['bose_templates'](triples))
   if defects:mode='four_row_obstruction';example=defects[0]
   else:
    h=sq['test'](triples)
    if h:mode='symmetric_square_'+h[0];example=h
    else:mode='survives_square_test'
  counts[mode]+=1;out.append([n,inf,mode,example])
print(json.dumps({'factorizations':396,'infinity_choices':3960,'counts':dict(counts),'ordered_result_sha256':hashlib.sha256(json.dumps(out,sort_keys=True).encode()).hexdigest(),'survivors':[r[:2] for r in out if r[2]=='survives_square_test']},indent=2))
