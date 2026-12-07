import json,sys
from pathlib import Path
from collections import Counter
S=1<<60;G=S//8
planes={int(path.stem.split('-')[-1]):json.loads(path.read_text()) for path in Path('.').glob('projection-*.json')}
assert len(planes)==12
specific={p:json.loads(Path('phase'+str(p)+'.json').read_text()) for p in [41,107]}
def sorted_min(p,a,b):
 def active(c):
  d=Counter();d[G]=p
  for val,n in c:
   val=int(val)
   if val>G:d[val]+=n;d[G]-=n
  assert min(d.values())>=0
  return [(v,n)for v,n in sorted(d.items())if n]
 aa=active(a);bb=active(b);i=j=ac=bc=0;result=Counter()
 while i<len(aa)and j<len(bb):
  v,n=aa[i];w,m=bb[j];use=min(n-ac,m-bc);result[min(v,w)]+=use;ac+=use;bc+=use
  if ac==n:i+=1;ac=0
  if bc==m:j+=1;bc=0
 assert sum(result.values())==p
 return [(v,n) for v,n in sorted(result.items())if v>G]
it=iter(sys.stdin);print(next(it).strip())
for text in it:
 k,s,old,delta,num=map(int,text.split());print(text.strip())
 for j in range(num):
  row=next(it);p,n,*xs=map(int,row.split());assert len(xs)==2*n
  if p not in planes:print(row.strip());continue
  bins=sorted_min(p,list(zip(xs[::2],xs[1::2])),planes[p][k][s]);
  if p in specific:bins=sorted_min(p,bins,specific[p][k][s]);
  print(p,len(bins),' '.join(f'{v} {m}' for v,m in bins))
