"""Check the guided constructor's actual fallback/discount selection for every reachable state."""
import json,math,pickle
from pathlib import Path
from collections import Counter
b=Path(__file__).resolve().parent;h=b.parent/'w99fixed17/frontier/dual/mixed/after103'
data=json.loads((h/'combined.json').read_text())['data'];hits=pickle.loads((b/'hits.pickle').read_bytes());Q=1<<256;S=1<<56;stats=Counter()
for i,(_,N,t,O,L,H,V,old,k) in enumerate(data):
 if not H:stats['arithmetic']+=1;continue
 ds={1}
 for q in O:ds|={q*v for v in ds if 2*q*v<=H}
 sub={p:(p,w,j,S*(j+1)//(j*(p+1))+1) for w in ds for p,j in hits[w] if L<=p<H}
 A=3*math.prod(O);B=1<<t;delta=Q*A-(Q+1)*B;U=H//8;window=[s for s in sub.values() if V<=s[0]]
 ranked=sorted(p for p in sub if p<U);guided_v=ranked[k] if k<len(ranked) else U;assert V==guided_v
 total=sum(a[3] for a in window)+S*(2*len(O)+4)//(H+1)+1;hard=V<U and S*delta<=Q*A*total
 if not hard:assert not old;stats['cutoff' if V==U else 'additive']+=1;continue
 need=(Q*A*total-S*delta)//(Q*A)+1
 options=[]
 for xx in window:
  for yy in window:
   if xx[0]>=yy[0]:continue
   g=math.gcd(xx[1],yy[1]);r=next((r for r in O if g%r==0 and O.count(r)<=1),None)
   if r:options.append((-min(xx[3],yy[3]),xx[0],yy[0],r))
 used=set();coins=0;ls=[]
 for nf,x,y,r in sorted(options):
  if x in used or y in used:continue
  ls.append([-nf,x,y]);used.update((x,y));coins-=nf
  if coins>=need or len(ls)>=3:break
 if coins>=need:
  assert not old or sorted(ls)==sorted(old),(i,old,ls)
  assert Q*A*(total-coins)<S*delta
  if not old:stats['prior_exact_now_valid_pair']+=1
  stats['rebate']+=1
 else:assert not old;assert (Q+1)*B*(H+1)**(len(O)+1)*math.prod(j*(p+1) for p,w,j,f in window)<Q*A*(H-1)**len(O)*(H-3)*math.prod(j*p-1 for p,w,j,f in window);stats['exact']+=1
out={'nodes':len(data),'counts':dict(stats),'semantics':'guided cutoff and deterministic rebating tested for every actual input; exact fallbacks recomputed'};(b/'guided-discounts.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
