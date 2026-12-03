from pathlib import Path
import sys,json
from emit_finite import rows
import emit_finite as emit
root=Path(__file__).resolve().parent.parent
for g in map(int,sys.argv[1:]):
 idx=[i for i,r in enumerate(rows) if r['g']==g]
 content=[]
 def contents(name,body):
  q=next(i for i,x in enumerate(body) if x.startswith('set_option maxRecDepth'))
  content.extend(body[q+1:]);content.append('')
 emit.write=contents
 if g!=2:emit.capsule(g)
 for i in idx:
  if i!=0:emit.record(i)
 head=emit.prelude(['CoreResult','Mathlib.Tactic.IntervalCases']+(['FiniteCore000'] if g==2 else []))
 content.extend([f'theorem results_g{g} (i : ℕ) (hi : i < (recordsFor {g}).size) : CoreResult (recordAt {g} i) := by',f'  change i < {len(idx)} at hi','  interval_cases i']+[f'  · exact result_{i}' for i in idx])
 (root/f'FiniteGroup{g}.lean').write_text('\n'.join(head+content+['end MO121687.FiniteGrid'])+'\n')
