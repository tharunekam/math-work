"""Verify the conditional wheel certificate; standard-library Python only.
Run with python (not -O) from this directory. Prior prime inventory is pinned.
"""
import base64,gzip,hashlib,json,math,sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
here=Path(__file__).resolve().parent
prior=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/'generation21-weighted-wheel/certificate.json.gz.b64'
raw=gzip.decompress(base64.b64decode(prior.read_bytes()))
assert hashlib.sha256(raw).hexdigest()=='a8d5086444de7f33ac029214dbbb663761ab7e3d6db7ac28ff54657526b6ab13'
p0=json.loads(raw);cut=p0['period_cutoff'];assert cut==180
proven=set()
for p,a,fac in p0['lucas']:
 p=int(p);fac=[(int(q),e) for q,e in fac];assert p not in proven
 if p==2:assert a==1 and not fac
 else:
  assert p>2 and all(q in proven and e>0 for q,e in fac) and len({q for q,e in fac})==len(fac)
  assert math.prod(q**e for q,e in fac)==p-1 and 1<a<p and pow(a,p-1,p)==1
  assert all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in fac)
 proven.add(p)
ps=list(map(int,p0['primes']));assert ps==sorted(set(ps)) and all(p in proven and p>2 for p in ps)
f=[0,1]
for _ in range(cut):f.append(f[-1]+f[-2])
seen=set()
for d in range(1,cut+1):
 g=math.gcd(f[d],f[d+1]-1);assert g>0
 for p in [2]+ps:
  if g%p==0:
   if p!=2:seen.add(p)
   while g%p==0:g//=p
 assert g==1,(d,g)
assert seen==set(ps) and len(ps)==123
cycles={}
for p in ps:
 a,b=0,1;F=[]
 for _ in range(cut):
  F.append(a);a,b=b,(a+b)%p
  if (a,b)==(0,1):break
 else:raise AssertionError(p)
 assert len(F)%2==0;cycles[p]=F
raw=gzip.decompress(base64.b64decode((here/'certificate.json.gz.b64').read_bytes()))
C=json.loads(raw)['cases'];assert len(C)==23
for odd in (True,False):
 for a in range(-1,3):
  for b in range(-1,5):
   full={'3':a,'5':b}
   assert sum(c['odd_target']==odd and all(full.get(p)==v for p,v in c['condition'].items()) for c in C)==1
out=[]
for c in C:
 m,k,odd=c['m'],c['k'],c['odd_target'];cond={int(p):a for p,a in c['condition'].items()};w=c['weights'];W=sum(w)
 assert type(odd) is bool and k==(20 if odd else 28) and m%6==0
 assert set(cond)<={3,5} and 3 in cond and all(-1<=a<p for p,a in cond.items())
 rs=[r for r in range(m) if (r%3==0)==odd];assert len(w)==len(rs) and W>0 and all(type(x) is int and x>=0 for x in w)
 def masses(d):
  h=[0]*d
  for r,x in zip(rs,w):h[r%d]+=x
  return h
 req=[];unknown=[]
 for p,F in cycles.items():
  if cond.get(p)==-1:continue
  P=len(F);d=math.gcd(P,m);h=masses(d);counts=Counter()
  for s,a in enumerate(F):counts[a]+=h[s%d]
  if p in cond:req.append(Q(d*counts[cond[p]],P*W))
  else:unknown.append(Q(d*max(counts.values()),P*W))
 tails=[]
 for d in range(2,m+1,2):
  if m%d:continue
  P=(cut//d+1)*d
  while math.gcd(P,m)!=d:P+=d
  h=masses(d);tails.append(Q(2*d*(max(h[::2])+max(h[1::2])),P*W))
 tail=max(tails);bound=sum(req)+sum(sorted(unknown+[tail]*k,reverse=True)[:k-len(req)]);assert bound<3,(cond,bound)
 out.append({'odd_target':odd,'condition':c['condition'],'m':m,'k':k,'bound':str(bound),'tail':str(tail)})
print(json.dumps({'certificate_sha256':hashlib.sha256(raw).hexdigest(),'cases':out,'max_bounds':{str(odd):str(max(Q(c['bound']) for c in out if c['odd_target']==odd)) for odd in (True,False)}},indent=2))
