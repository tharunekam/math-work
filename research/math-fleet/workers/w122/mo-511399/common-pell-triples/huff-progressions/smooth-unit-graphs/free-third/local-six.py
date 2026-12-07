import math,itertools,sys,json
from collections import Counter
from pathlib import Path
from functools import lru_cache
mods=[8,9,5,7,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53,59,61,64,67,71,73,79,81,83,89,97,101,103,107,109,113,121,125,127,128,131,137,139,149,151,157,163,167,169,173,179,181,191,193,197,199,211,223,227,229,233,239,241,243,251,256,257]
@lru_cache(None)
def masks(t,d,m):
 good={d*i*i%m for i in range(m)};return sum(1<<c for c in range(m) if (1+t*c)%m in good)
def test(n):
 pools=json.load(open(f'unit-pair-pools-{n}.json'));primes=[2,3,5,7,11,13,17,19,23,29,31][:n];count=g_iters=0;surv=[];hist=Counter()
 for A,B,hs in pools:
  ds={}
  for h in hs:
   v=(1+A*h)*(1+B*h);d=1
   for p in primes:
    i=0
    while v%p==0:v//=p;i+=1
    if i%2:d*=p
   assert math.isqrt(v)**2==v;ds[h]=d
  for hs6 in itertools.combinations(hs,6):
   count+=1;g=math.gcd(*hs6)
   for m in mods:
    mask=(1<<m)-1
    for h in hs6:
     mask&=masks((h//g)%m,ds[h]%m,m)
     if not mask:break
    if not mask:hist[m]+=1;break
   else:surv.append([A,B,hs6,[ds[h] for h in hs6],g])
 print(n,count,len(surv),dict(sorted(hist.items())),flush=True)
 Path(f'unit-mod-six-{n}.json').write_text(json.dumps({'n':n,'total':count,'excluded':hist,'survivors':surv},separators=(',',':'))+'\n')
if __name__=='__main__':test(int(sys.argv[1]))
