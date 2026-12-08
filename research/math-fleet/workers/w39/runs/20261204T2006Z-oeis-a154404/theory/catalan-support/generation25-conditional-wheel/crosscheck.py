"""Independent exact joint-period replay, using the same certified inventory.
Run verify.py first to check completeness and primality of that inventory.
"""
import base64,gzip,json,math,sys
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
here=Path(__file__).resolve().parent
prior=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/'generation21-weighted-wheel/certificate.json.gz.b64'
ps=list(map(int,json.loads(gzip.decompress(base64.b64decode(prior.read_bytes())))['primes']))
C=json.loads(gzip.decompress(base64.b64decode((here/'certificate.json.gz.b64').read_bytes())))['cases']
# Check unique case coverage by an independent direct selector.
for odd in (True,False):
 for a in range(-1,3):
  for b in range(-1,5):
   want={'3':a}
   if a==0 or (odd and a==2):want['5']=b
   assert sum(c['odd_target']==odd and c['condition']==want for c in C)==1
out=[]
for c in C:
 m,k,odd=c['m'],c['k'],c['odd_target'];cond={int(p):a for p,a in c['condition'].items()};w=[0]*m
 for r,v in zip((r for r in range(m) if (r%3==0)==odd),c['weights']):w[r]=v
 W=sum(w);required=Q(0);unknown=[];nreq=0
 for p in ps:
  if cond.get(p)==-1:continue
  a,b=0,1;F=[]
  for _ in range(180):
   F.append(a);a,b=b,(a+b)%p
   if (a,b)==(0,1):break
  else:raise AssertionError(p)
  L=math.lcm(m,len(F));counts=defaultdict(int)
  for i in range(L):counts[F[i%len(F)]]+=w[i%m]
  if p in cond:
   required+=Q(counts[cond[p]],W*(L//m));nreq+=1
  else:unknown.append(Q(max(counts.values()),W*(L//m)))
 # All first eligible periods occur within m consecutive integers above cutoff.
 # Later repetitions of d=gcd(P,m) have a larger denominator.
 hm={d:[sum(w[r::d]) for r in range(d)] for d in range(2,m+1,2) if m%d==0}
 tails=[]
 for P in range(182,2*m+182,2):
  d=math.gcd(P,m);h=hm[d];tails.append(Q(2*d*(max(h[::2])+max(h[1::2])),P*W))
 tail=max(tails);bound=required+sum(sorted(unknown+[tail]*k,reverse=True)[:k-nreq]);assert bound<3
 out.append({'odd_target':odd,'condition':c['condition'],'m':m,'k':k,'bound':str(bound),'tail':str(tail)})
print(json.dumps(out,indent=2))
