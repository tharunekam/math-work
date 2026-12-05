from itertools import combinations,permutations
from functools import reduce
from operator import xor
from collections import Counter
def boundary(t):return [t^(1<<i) for i in range(t.bit_length()) if t>>i&1]
def family(n,b,odd):
 O=set(odd);ts=[x for x in range(1<<n) if x.bit_count()==4];ti={x:i for i,x in enumerate(ts)};fs=[x for x in range(1<<n) if x.bit_count()==5];bd={x:sum(1<<ti[t] for t in boundary(x)) for x in fs};unique=set()
 for a in range(n):
  v=1<<a;base=[x for x in fs if not x&v];obj=sum(1<<ti[t] for t in O if not t&v);mask=sum(1<<ti[t] for t in ts if not t&v)
  for k in range(b*(n-5)//n+1):
   for q in combinations(base,k):
    res=reduce(xor,(bd[x] for x in q),obj)&mask
    if res.bit_count()!=b-k:continue
    f=tuple(sorted(q+tuple(ts[i]|v for i in range(len(ts)) if res>>i&1)));unique.add(f)
 def include(f):
  ext=reduce(int.__or__,f)&~reduce(int.__or__,O)
  if any(sum(bool(x&(1<<i)) for x in f)==5 for i in range(n) if ext>>i&1):return False
  cnt=Counter(r for x in f for r in boundary(x))
  return max(cnt.values())<=3
 return sorted(f for f in unique if include(f))
o=[39,43,53,58,60,71,75,85,90,92,102,105,108,113,114];eight=sorted(set(boundary(31))^set(boundary(47)))
for p in [2,4,6,8,10]:
 for f in family(8 if p<6 else 7,15-p,o):print('u',p,*f)
 for f in family(6 if p<8 else 7,p,eight):print('v',p,*f)
