"""Join all residue degrees, conservatively allowing independent signs at distinct marked primes."""
from pathlib import Path
from fractions import Fraction
import json
P=Path(__file__).resolve().parent
# Avoid reusing whole prior filtering procedure for the integer lifting condition.
def possible_x(p,t):
 if t==p:return True
 u=(t**5-2)%p;v=(-5*(t**3-2))%p;w=4*(t-2)%p
 if not u:return (not w if not v else pow((-w*pow(v,-1,p))%p,(p-1)//2,p)!=p-1)
 d=(v*v-4*u*w)%p
 rt=ROOTS.get(d,None)
 if rt is None:return False
 return any(((-v+sg*rt)*pow(2*u,-1,p))%p in ROOTS for sg in [-1,1])
base=json.loads((P/'result.json').read_text())['surviving_cosets'];rows=[];surv=set(base);ctl=[set(range(128)) for j in range(5)];ct=[(2,1),(1,2),(-4,1),(8,7),(-10,13)]
for p,fib,prs in map(json.loads,(P/'higher-places.jsonl').read_text().splitlines()):
 ROOTS={x*x%p:x for x in range(p)};fmt=(1<<(p+1))-1
 # convert base-4 membership digits into two binary direction bitsets.
 # Bit p-t corresponds to t; leading zeros in the packed integer are intentional.
 accept0=[fmt for i in range(128)];dcount=[]
 for j,deg,code,sigs in prs:
  dcount.append(deg)
  x=sigs;s0=s1=0
  for k in range(p+1):
   h=x&3;x>>=2
   if h&1:s0|=1<<k
   if h&2:s1|=1<<k
  assert x==0
  for i in range(128):accept0[i]&=s1 if (i&code).bit_count()%2 else s0
 ints=sum(1<<(p-t) for t in range(p+1) if possible_x(p,t))
 masks=[z&fib&ints for z in accept0];keep=[i for i in base if masks[i]];surv.intersection_update(keep)
 for j,(a,b) in enumerate(ct):
  t=a*pow(b,-1,p)%p if b%p else p
  h={i for i in range(128) if (accept0[i]&fib)>>(p-t)&1}
  ctl[j].intersection_update(h);assert ctl[j],('positive control failed',j,p)
 rows.append(dict(p=p,marked_degrees=dcount,possible_from_first_stage=keep,t_count_for_16=[masks[i].bit_count() for i in base]))
(P/'higher-details.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
print(json.dumps(dict(alpha_classes_before=base,after=sorted(surv),counts=[len(base),len(surv)],constraint_primes=len(rows),marked_places=sum(len(k['marked_degrees']) for k in rows),maximum_residue_degree=max(max(k['marked_degrees']) for k in rows),known_directions_global_control_masks=[sorted(c) for c in ctl],original_solved=False),indent=2))
