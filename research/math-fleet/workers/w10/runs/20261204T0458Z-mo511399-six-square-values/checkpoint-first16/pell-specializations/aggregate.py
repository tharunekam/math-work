from pathlib import Path
from math import isqrt
import json,hashlib
from scan import known
here=Path(__file__).resolve().parent;root=here.parent
pre=json.loads((here/'preflight.json').read_text())
old=[json.loads((root/'elliptic-search'/f).read_text()) for f in ('cf-published120.json','cf-followup120.json')]
rows=[]
for t,s in [(4,27),(47,274)]: # the Pell ordinate is recalculated before use
 s=isqrt(33*t*t+46*t+17);b=12*t+7;c=12*t*t+19*t+8
 r=next(r for table in old for r in table if r['triple']==[1,b,c] and r.get('status')=='exhausted_to_bound')
 rows.append(dict(index=len(rows)+1,t=t,s=s,abc=[1,b,c],upper_bound=r['xmax'],all_x=r['all_positive_inputs'],new_this_run=False))
r=json.loads((root/'last-five-curve'/'complete-1e120.json').read_text())
rows.append(dict(index=3,t=9932,s=57059,abc=r['triple'],upper_bound=r['bounded_x'],all_x=r['all_positive'],new_this_run=True))
for e in pre:
 t=e['t'];ix=e['index']
 rr=[]
 for f in (f'native-{t}.json',f'cf-{t}.json',f'complete-{t}.json'):
    p=here/f
    if p.exists():
        a=json.loads(p.read_text())
        if a.get('status','complete')=='complete':rr.append((f,a))
 if not rr:continue
 f,r=rr[0]
 assert all(q['all_x']==r['all_x'] for _,q in rr)
 rows.append(dict(index=ix,t=t,s=e['s'],abc=r['abc'],upper_bound=r['upper_bound'],all_x=r['all_x'],new_this_run=True,certificate=f,raw_classes=r.get('raw_k_count',r.get('raw_classes')),searched_classes=r.get('after_local',r.get('searched_classes')),pell_pairs=r['pell_solutions']))
assert [r['index'] for r in rows]==list(range(1,17))
for r in rows:
 t,s=r['t'],r['s'];a,b,c=r['abc'];assert s*s==33*t*t+46*t+17 and r['all_x']==known(t,s)
 ys=[]
 for x in r['all_x']:
    assert x>0 and x<=int(r['upper_bound']);n=(a*x+1)*(b*x+1)*(c*x+1);y=isqrt(n);assert y*y==n;ys.append(str(y))
 r['verified_square_roots']=ys
out=dict(scope='First 16 positive Pell parameters; all positive integer x up to each stated finite bound',cases=rows,six_witness_found=False)
(here/'first16-summary.json').write_text(json.dumps(out,indent=2)+'\n')
