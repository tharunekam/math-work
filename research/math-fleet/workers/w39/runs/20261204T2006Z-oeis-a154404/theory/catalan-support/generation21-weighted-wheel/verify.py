"""Exact verifier; standard-library Python only. No LP or primality oracle."""
import json,math,sys,hashlib
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
pfile=Path(sys.argv[1] if len(sys.argv)>1 else 'certificate.json')
raw=pfile.read_bytes(); obj=json.loads(raw); cutoff=obj['period_cutoff'];assert cutoff==180
proven=set()
for p,a,factors in obj['lucas']:
 p=int(p); factors=[(int(q),e) for q,e in factors];assert p not in proven
 if p==2:assert a==1 and not factors
 else:
  assert p>2 and all(q in proven and e>0 for q,e in factors) and len({q for q,e in factors})==len(factors)
  assert math.prod(q**e for q,e in factors)==p-1
  assert 1<a<p and pow(a,p-1,p)==1
  assert all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in factors)
 proven.add(p)
ps=list(map(int,obj['primes']));assert ps==sorted(set(ps)) and all(p in proven and p>2 for p in ps)
f=[0,1]
for _ in range(cutoff):f.append(f[-1]+f[-2])
seen=set()
for d in range(1,cutoff+1):
 g=math.gcd(f[d],f[d+1]-1); assert g>0
 for p in [2]+ps:
  if g%p==0:
   if p!=2:seen.add(p)
   while g%p==0:g//=p
 assert g==1,(d,g)
assert seen==set(ps)
cycles={}
for p in ps:
 a,b=0,1; vals=[]
 for _ in range(cutoff):
  vals.append(a);a,b=b,(a+b)%p
  if (a,b)==(0,1):break
 else:raise AssertionError((p,'no cycle'))
 assert len(vals)%2==0
 cycles[p]=vals
out={'certificate_sha256':hashlib.sha256(raw).hexdigest(),'period_cutoff':cutoff,'odd_primes':len(ps),'lucas_primes':len(proven),'cases':[]}
for c in obj['cases']:
 m=c['m'];k=c['k'];odd=c['odd_target'];rs=[r for r in range(m) if (r%3==0)==odd];w=c['weights']; W=sum(w)
 assert m%6==0 and len(rs)==len(w) and W>0 and all(isinstance(x,int) and x>=0 for x in w)
 def masses(d):
  h=[0]*d
  for r,x in zip(rs,w):h[r%d]+=x
  return h
 U={}
 for p,F in cycles.items():
  P=len(F);g=math.gcd(P,m);h=masses(g);counts=Counter()
  for s,a in enumerate(F):counts[a]+=h[s%g]
  U[p]=Q(g*max(counts.values()),P*W)
 tails=[]
 for d in range(2,m+1,2):
  if m%d:continue
  # P even; d=gcd(P,m); find least possible unlisted period.
  P=(cutoff//d+1)*d
  while math.gcd(P,m)!=d:P+=d
  h=masses(d);tails.append((Q(2*d*(max(h[::2])+max(h[1::2])),P*W),d,P))
 tail,d,P=max(tails)
 top=sorted([(z,str(p)) for p,z in U.items()]+[(tail,'tail')]*k,reverse=True)[:k]
 bound=sum((z for z,_ in top),Q(0));assert bound<3,(odd,bound)
 out['cases'].append({'odd_target':odd,'m':m,'k':k,'weight_total':W,'nonzero_weights':sum(x>0 for x in w),'tail_bound':str(tail),'tail_worst_gcd':d,'tail_min_period':P,'top_sum':str(bound),'top':[[name,str(z)] for z,name in top],'decimal_for_display':float(bound),'conclusion_minimum_distinct_odd_primes':k+1})
print(json.dumps(out,indent=2))
