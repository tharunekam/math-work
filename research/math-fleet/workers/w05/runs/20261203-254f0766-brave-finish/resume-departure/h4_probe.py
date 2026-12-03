"""Numerical proposals for aligned three-residual coverage using forbidden triple-mask differences; exploratory."""
import itertools,functools,math
from collections import Counter
from bisect import bisect_left
@functools.cache
def masks(s,h,rep=False):
 powers=[1<<j for j in range(s)]
 return sorted(set(sum(E) for k in range(h+1) for E in (itertools.combinations_with_replacement if rep else itertools.combinations)(powers,k)))
def tau(j):
 return {7:.483,8:.342,9:.252,10:.20,11:.166,12:.149,13:.141,14:.129,15:.122,16:.119,17:.117,18:.116}.get(j,.116 if j<23 else .053)
@functools.cache
def forbid(s,cap):
 # full globally protected two-masks and three-masks with sum <B/4 and min <B/512.
 B=1<<s
 protected_by_rank=[[],[],[],[]]
 for k in range(4):
  for E in itertools.combinations([1<<j for j in range(s)],k):
   if k<3 or (s-(min(E).bit_length()-1)>=7 and sum(E)/B+tau(s-(min(E).bit_length()-1))<.7):
    protected_by_rank[k].append(sum(E))
 D=set()
 for k,U in enumerate(protected_by_rank):
  V=masks(s+1,k,True)
  for a in U:
   l=bisect_left(V,a-cap+1);r=bisect_left(V,a+cap)
   D.update(abs(a-x) for x in V[l:r])
 D.discard(0)
 return D
def weights(s,W,block,shift):
 E=masks(s+1,3,True)
 events=Counter()
 for e in E:
  events[shift-e]+=1;events[shift+W-e]-=1
 pos=sorted(events);active=0;bins={}
 for x,y in zip(pos,pos[1:]):
  active+=events[x]
  if active:
   for z in range(x//block,(y-1)//block+1):
    bins[z]=max(bins.get(z,0),active)
 return Counter(bins.values())
def bound(s,W,block,shift=0):
 sc=weights(s,W,block,shift)
 D=forbid(s,block); K=2*(block-1-len(D))
 # for K=0 exactly cap1 each
 if K==0:return sum(i*j for i,j in sc.items())
 lo=0;hi=max(sc)*256
 # convex integer dual approximate
 def H(p):
  h=p*K
  for b,count in sc.items():
   k=(256*b+p-1)//p
   h+=(256*b*k-p*(k*(k-1)//2))*count
  return h//256
 while hi-lo>5:
  a=lo+(hi-lo)//3;b=hi-(hi-lo)//3
  if H(max(1,a))<H(max(1,b)):hi=b
  else:lo=a
 return min(H(p) for p in range(max(1,lo),hi+1))
if __name__=='__main__':
 import sys
 for s in map(int,sys.argv[1:]):
  for W in (128,512,2048,8192,32768,131072,524288,2097152):
   best=min((bound(s,W,d,sh),d,sh) for d in [256,512,1024,1189,2048,4096,8192] for sh in [0,d//2])
   if best[0]<W:
    print(s,W,best,'fraction',W/2**s,flush=True);break
  else:print(s,'over',flush=True)
