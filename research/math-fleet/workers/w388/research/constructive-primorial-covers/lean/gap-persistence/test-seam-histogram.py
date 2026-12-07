"""Check ordinary visible boundary gaps by integer gcd independently of Lean."""
from pathlib import Path
from math import gcd,isqrt
import json
is_prime=lambda n: n>=2 and all(n%d for d in range(2,isqrt(n)+1))
primes=[p for p in range(2,128) if is_prime(p)]
m=1
rows=[]
for q in primes:
 if q>=5:
  phases=[]
  for t in range(1,q):
   center=m*t; product=m*q; a=center-1; b=center+1
   while gcd(a,product)>1:a-=1
   while gcd(b,product)>1:b+=1
   assert 0<a<center<b<product
   if (center+1)%q==0:
    assert a==center-1 and b==center+q
   elif (center-1)%q==0:
    assert a==center-q and b==center+1
   else:assert (a,b)==(center-1,center+1)
   if b-a==q+1:phases.append(t)
  assert len(phases)==2 and sum(phases)==q
  rows.append({'new_prime':q,'old_primorial':str(m),'short_seams':q-3,
               'long_seams':2,'long_width':q+1,'long_copy_indices':phases})
 m*=q
out={'checked_new_primes':len(rows),'checked_internal_seams':sum(r['new_prime']-1 for r in rows),
     'largest_new_prime':rows[-1]['new_prime'],'exact_integer_gcd':'math.gcd',
     'matched_all_exact_endpoints':True,'cases':rows}
p=Path(__file__).with_name('seam-histogram.json');p.write_text(json.dumps(out,indent=2)+'\n')
print(out['checked_new_primes'],out['checked_internal_seams'],out['cases'][-1])
