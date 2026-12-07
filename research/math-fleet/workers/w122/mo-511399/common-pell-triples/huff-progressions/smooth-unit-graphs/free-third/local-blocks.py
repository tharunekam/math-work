import math,sys,json
from collections import defaultdict
from unit_support_divisors import divisor_data
def prep(n):
 ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53][:n];pools=json.load(open(f'unit-pair-pools-{n}.json'));out=open(f'unit-six-blocks-{n}.txt','w')
 for A,B,hs in pools:
  group=defaultdict(list)
  for h in hs:
   v=(1+A*h)*(1+B*h);d=1
   for p in ps:
    k=0
    while v%p==0:v//=p;k+=1
    if k%2:d*=p
   assert math.isqrt(v)**2==v
   for g in divisor_data(h):group[g].append((h,d))
  for g,rows in group.items():
   if len(rows)<6:continue
   out.write(f'{A} {B} {g} {len(rows)}\n')
   for h,d in rows:out.write(f'{h} {d}\n')
 out.close()
if __name__=='__main__':prep(int(sys.argv[1]))
