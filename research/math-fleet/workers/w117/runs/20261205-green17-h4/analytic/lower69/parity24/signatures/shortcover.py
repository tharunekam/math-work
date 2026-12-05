"""Compress the original odd-step blue progressions separating the two twelve-red catalogues."""
from pathlib import Path
import hashlib,random,json,sys,time
d=Path(__file__).resolve().parent;kind=sys.argv[1];w=d/('full.'+kind+'.txt');X=[tuple(map(int,v.split())) for v in w.read_text().splitlines()];N=len(X);univ=(1<<N)-1
P=[sum(1<<t for t in xs) for xs in X];has=[0]*139
for i,xs in enumerate(X):
 for x in xs:has[x]|=1<<i
rows=[]
for step in range(1,18,2):
 for a in range(278-16*step):
  pos=[a+j*step for j in range(17)]
  left=[x//2 for x in pos if x%2==0];right=[x//2 for x in pos if x%2]
  em=sum(1<<x for x in left);om=sum(1<<x for x in right);hit=0
  for x in right:hit|=has[x]
  rows.append((a,step,em,om,hit))
def sufficient(order):
 for e in P:
  bits=univ
  for r in order:
   if e&rows[r][2]==0:
    bits&=rows[r][4]
    if not bits:break
  if bits:return False
 return True
def sieve(seed):
 rng=random.Random(seed);alive=[univ]*N;chosen=[];available=list(range(len(rows)));uncovered=list(range(N))
 while uncovered:
  sample=rng.sample(uncovered,min(320,len(uncovered)));pairs=[]
  for i in sample:
   l=alive[i]
   if not l:continue
   off=rng.randrange(N);t=l>>off
   j=((t&-t).bit_length()-1+off) if t else (l&-l).bit_length()-1
   pairs.append((P[i],P[j]))
  weights=[sum(1 for e,o in pairs if (e&rows[r][2])==0 and (o&rows[r][3])==0) for r in available]
  h=max(weights);assert h>0
  r=available.pop(next(i for i,v in enumerate(weights) if v==h));chosen.append(r)
  _,_,em,_,hit=rows[r]
  for i in uncovered:
   if P[i]&em==0:alive[i]&=hit
  uncovered=[i for i in uncovered if alive[i]]
  if len(chosen)>200:raise RuntimeError('large cover')
 for r in reversed(chosen.copy()):
  test=[x for x in chosen if x!=r]
  if sufficient(test):chosen=test
 assert sufficient(chosen)
 return chosen
def maxima(vals):
 top=[]
 for m in sorted(set(vals),key=lambda z:-z.bit_count()):
  if not any(m&~old==0 for old in top):top.append(m)
 return sorted(top)
def analyze(C):
 eh=[sum(1<<z for z,r in enumerate(C) if e&rows[r][2]) for e in P]
 oh=[sum(1<<z for z,r in enumerate(C) if e&rows[r][3]) for e in P]
 maxe=maxima(eh);maxo=maxima(oh);full=(1<<len(C))-1
 assert all((a|b)!=full for a in maxe for b in maxo)
 return {'row_count':len(C),'progressions':[[rows[r][0],rows[r][1]] for r in C], 'distinct_even_hit_masks':len(set(eh)),'distinct_odd_hit_masks':len(set(oh)), 'even_maxima':maxe,'odd_maxima':maxo}
best=None
for seed in range(int(sys.argv[2])):
 ans=analyze(sieve(seed));quality=(len(ans['even_maxima'])+len(ans['odd_maxima']),ans['row_count'])
 print(seed,ans['row_count'],len(ans['even_maxima']),len(ans['odd_maxima']),quality,flush=True)
 if best is None or quality<best:
  ans.update({'catalogue':hashlib.sha256(w.read_bytes()).hexdigest(),'population':N,'seed':seed})
  (d/('blue-cover-'+kind+'.json')).write_text(json.dumps(ans,indent=2)+'\n')
  best=quality
