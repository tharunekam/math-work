from math import prod
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json,pickle,re,ast,sys
b=Path(__file__).resolve().parent;here=b.parent/'w99fixed17/frontier/dual/mixed/after103'
d=json.loads((here/'combined.json').read_text());data=d['data'];ks={int(k):v for k,v in d['requests'].items()};hits=pickle.loads((b/'hits.pickle').read_bytes());src=next((here/'candidate-v3/proofs').glob('*.lean')).read_text()
keys={int(i):(int(n),int(t),tuple(ast.literal_eval(o))) for i,n,t,o in re.findall(r'^def ck(\d+) : Key := ⟨(\d+),(\d+),(\[[^\]]+\])⟩',src,re.M)}
cut={int(i):{keys[int(k)] for k in re.findall(r'ck(\d+)',cs)} for i,cs in re.findall(r'^def cl(\d+) : List Key := \[([^\]]*)\]',src,re.M)}
key=lambda i:(data[i][1],data[i][2],tuple(data[i][3]));kid=[];end=[0]*len(data);kid=[None]*len(data)
for i in range(len(data)-1,-1,-1):
 j=i+1;cs=[]
 for _ in range(data[i][-1]):cs.append(j);j=end[j]
 kid[i]=cs;end[i]=j
where={key(i):i for i in range(len(data))};fixed={5,7,11,13,17,19,23,31,37,43,47,61,103,137,547}
def board(ids):
 ids=sorted(ids,key=lambda i:data[i][5]);n=len(ids);base=(1<<n)-1;tags={};freq={};used={};lo=min(data[i][4] for i in ids);hs=[data[i][5] for i in ids]
 for bi,i in enumerate(ids):
  H=hs[bi];O=data[i][3]
  for q,u in Counter(O).items():tags[q]=tags.get(q,0)|(1<<bi);freq[q]=max(freq.get(q,0),u)
  if H:
   ds={1}
   for q in O:ds|={q*w for w in ds if 2*q*w<=H}
   for w in ds:used[w]=H
 qs=[q for q in sorted(tags) for _ in range(freq[q])];tests=0
 def check(w,m,H):
  nonlocal tests
  tests+=1
  if w not in ks or H>=w<<(ks[w]+1):return False
  # A masked overapproximation only requires the source's full visible hit range to be in this board's book.
  if H>used.get(w,0):
   if any(max(lo,used.get(w,0))<=p<H for p,j in hits[w]):return False
  return True
 def scan(j,w,m,H):
  for k in range(j,len(qs)):
   q=qs[k];v=w*q
   if 2*v>H:break
   a=m&tags[q]
   if not a:continue
   vH=hs[a.bit_length()-1]
   if 2*v<=vH and (not check(v,a,vH) or not scan(k+1,v,a,vH)):return False
  return True
 # A single remaining 3 must never be charged for a candidate consuming two copies of 3.
 # Mixed lanes with no such event have precisely their original active windows.
 if 3 in freq and freq[3]>1:
  limited=sum(1<<j for j,i in enumerate(ids) if data[i][3].count(3)==1)
  if limited:
   for w,high in used.items():
    if w%9:continue
    m=limited
    for q,tag in tags.items():
     if w%q==0:m&=tag
    if not m:continue
    atoms=[p for p,j in hits[w] if lo<=p<high]
    while m and atoms:
     bit=m&-m;m-=bit;i=ids[bit.bit_length()-1];low,target=data[i][4:6]
     if any(low<=p<target for p in atoms):return False,tests
 return (check(1,base,hs[-1]) and scan(0,1,base,hs[-1])),tests
s={}
for mode in sys.argv[1:] or ['original','simple','repair']:
 stat=Counter();hist=Counter()
 def emit(xs):
  ok,n=board(xs);stat['boards']+=1;stat['rows']+=n;stat['states']+=len(xs)
  if not ok:stat['failed']+=1
  hist[min(5,len(xs)//10)]+=1
 def arrange(i,outer):
  xs=[i];du=len(set(data[i][3]))!=len(data[i][3])
  for c in kid[i]:
   if key(c) in outer:continue
   ys=arrange(c,outer);other=len(set(data[c][3]))!=len(data[c][3]);allowed=(du==other)
   if len(xs)+len(ys)>240:emit(ys);continue
   if mode=='simple':allowed=True
   if mode=='repair' and not allowed:
    possible,count=board(xs+ys);allowed=possible;stat['mixed_tested']+=1
    if allowed:stat['mixed_accepted']+=1
   if allowed:xs=ys+xs
   else:emit(ys)
  return xs
 for ix,k in keys.items():emit(arrange(where[k],cut[ix]))
 s[mode]=dict(stat);print(mode,stat,hist,flush=True)
(b/'merge-results.json').write_text(json.dumps(s,indent=2)+'\n')
