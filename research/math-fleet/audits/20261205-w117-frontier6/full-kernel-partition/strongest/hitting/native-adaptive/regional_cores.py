"""Rank source-only positive clauses by the exact number of still-uncovered guarded roots they would exclude."""
import json,gzip,collections,itertools
from pathlib import Path
from join_ascending import State,masks,pos
here=Path(__file__).resolve().parent
roster=json.loads(gzip.decompress((here.parents[1]/'historical-six/projected-units/catalogue14/secondary/source-guards.json.gz').read_bytes()))
known=set(json.loads((here/'global1282.json').read_bytes())['ids'])|{1218,1705}
guards={};support=collections.defaultdict(set)
for i in range(1200,1801):
 if i in known:continue
 s=State(roster[i])
 while True:
  changes=False
  for j,m in enumerate(masks):
   if m&s.red:continue
   avail=m&~s.blue
   if not avail:raise ValueError(('already bare',i))
   if not (avail & (avail-1)):
    s.paint(avail.bit_length());changes=True
  if not changes:break
 guards[i]=sorted(x+1 for x in s.history)
 for x in guards[i]:support[x].add(i)
out=here/'red-cohorts';out.mkdir(exist_ok=True)
candidates={}
for i,rr in guards.items():
 for keep in [tuple(rr),tuple(sorted(x for x in roster[i]if x>0))]:
  ids=set.intersection(*(support[x]for x in keep));candidates[keep]=sorted(ids)
for m in range(5,11):
 # distinct group intersections have exact implication support; their common forced reds maximise the chance of proof.
 for i,a in guards.items():
  for j,b in guards.items():
   if j>=i:continue
   common=tuple(sorted(set(a)&set(b)))
   if len(common)==m and common not in candidates:candidates[common]=sorted(set.intersection(*(support[x]for x in common)))
plan=[dict(reds=list(k),ids=v)for k,v in candidates.items()if len(v)>=2 and len(k)>=5]
plan.sort(key=lambda q:(-len(q['ids']),-len(q['reds']),q['reds']))
(out/'plan.json').write_text(json.dumps(dict(region=[1200,1800],already_checked=sorted(known),guards=guards,motifs=plan),separators=(',',':'))+'\n')
for p in plan[:12]:print(p['reds'],len(p['ids']),p['ids'][:16],flush=True)
