"""Regenerate exact final23.json using post-ECM model, independently verify all retained rows.
Run in inherited archive directory, with live-next-ecm.py OR remote replay-compact.py as argv[1]."""
import runpy,sys,json
from itertools import product
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
m=runpy.run_path(sys.argv[1]);m['update'](True);C=m['C'];opts=m['opts']
out=[]
for l in Path('selected23.txt').read_text().splitlines():
 p,u,f,fs,tested,baseline,bc,covered,count,low,n=l.split();p=int(p);parse=lambda x:tuple(map(int,x.split(','))) if x!='-' else ();u=parse(u);f=parse(f);fs=list(map(parse,fs.split(';')))
 T=tuple(q for q in u if q in ({7,13,19,23,29} if p==0 else {7,13,29}));full=[(b,c,sc) for b,c in ([(0,3)] if p==0 else [(1,4),(2,5)]) for sc in product(*(sorted(C[q,b,c]) for q in T))]
 def values(row):
  ix=[j for j,q in enumerate(T) if q not in row['free']];tab={tuple(x['loss']):Fraction(x['survive'],x['N']) for x in row['rows']};v=[]
  for b,c,sc in full:
   allowed=set(product(*(opts[sc[j][0]] for j in ix)))|set(product(*(opts[sc[j][1]] for j in ix)))
   v.append(max(tab[x] for x in allowed&tab.keys()))
  return v
 orig=m['solve'](p,u,f,23+p);v0=values(orig);assert min(v0)==Fraction(baseline) and sum(x>0 for x in v0)==int(bc)
 rec=[m['solve'](p,u,F,23+p) for F in fs];assert sum(m['verify'](r) for r in rec)==int(n)
 best=list(map(max,zip(*(values(r) for r in rec))));assert len(full)==int(count) and sum(x>0 for x in best)==int(covered) and min(best)==Fraction(low)
 out.append(dict(parity=p,U=u,k=23+p,baseline=baseline,count=int(count),covered=int(covered),minimum=low,tested=int(tested),records=rec,unresolved=[(b,c,sc,str(best[j])) for j,(b,c,sc) in enumerate(full) if best[j]<=0],baseline_covered=int(bc),rows_verified=int(n)))
raw=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';assert sha256(raw.encode()).hexdigest()=='011742de4cd33d79e220bcbe79fe04b463ab0ef99cb161b29bba46b521e66eed';Path('final23.json').write_text(raw);print('PASS exact raw SHA256')
