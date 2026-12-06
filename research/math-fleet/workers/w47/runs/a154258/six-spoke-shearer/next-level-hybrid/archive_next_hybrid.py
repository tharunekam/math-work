"""Resolve negative cases in the new fixed-digit census using free digits."""
from archive_next_census import *
if __name__=='__main__':
 prior=json.load(open('archive-next-census.json'));targets=[(r['parity'],tuple(r['U'])) for r in prior if Fraction(r['minimum'])<=0];assert len(targets)==5
 out=[];fail=[]
 for p,u in targets:
  qs=sorted(u,key=lambda q:((11,31,19,13,7,17,23,29).index(q)))
  for F in [(q,) for q in qs]+[tuple(sorted(t)) for t in combinations(qs,2)]:
   r=solve(p,u,F,20+p);print(p,u,F,r['minimum'],len(r['rows']),flush=True)
   if Fraction(r['minimum'])>0:out.append(r);break
  else:fail.append((p,u))
  Path('archive-next-hybrid-positive.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
  Path('archive-next-hybrid-fail.json').write_text(json.dumps(fail)+'\n')
 print('positive',len(out),'failed',len(fail))
