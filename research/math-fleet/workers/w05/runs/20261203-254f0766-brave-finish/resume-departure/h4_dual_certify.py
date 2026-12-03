"""Generate integer price witnesses; verifier re-evaluates each one."""
from collections import Counter
import json,sys
from h4_masks import banned,payments
rows=[(20,101377,2048,1024),(21,253953,4096,0),(22,348161,4096,0),(23,491521,4096,2048),(24,770049,4096,0),(25,1179649,8192,4096),(26,1425370,8192,4096),(27,1769473,8192,4096)]
def bin_max(s,W,d,shift):
  events=Counter()
  for e in payments(s,3):
    events[shift-e]+=1
    events[shift+W-e]-=1
  boundaries=sorted(events)
  levels={}
  count=0
  for x,y in zip(boundaries,boundaries[1:]):
    count+=events[x]
    if count:
      for block in range(x//d,(y-1)//d+1):
        levels[block]=max(count,levels.get(block,0))
  return Counter(levels.values())

def certify(s,W,d,sh):
  B=bin_max(s,W,d,sh)
  K=2*(d-1-len(banned(s,d)))
  m=256
  def score(p):
    ans=p*K
    for b,v in B.items():
      k=(m*b+p-1)//p
      ans+=(m*b*k-p*k*(k-1)//2)*v
    return ans//m
  lo=1;hi=m*max(B)
  while hi-lo>5:
    x=lo+(hi-lo)//3;y=hi-(hi-lo)//3
    if score(x)<score(y):hi=y
    else:lo=x
  price=min(range(lo,hi+1),key=score)
  u=score(price)
  if u>=W: raise ValueError((s,W,d,sh,u))
  return [s,W,d,sh,price,m,u]
if __name__=='__main__':
  result=[certify(*r) for r in rows]
  print(json.dumps(result,indent=1))
