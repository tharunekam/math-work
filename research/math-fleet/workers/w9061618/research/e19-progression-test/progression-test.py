import itertools,json,sys
from pathlib import Path
P=13
universe=set(range(P))
def find(ms):
 triples=[[v for v in range(12) if m>>v&1] for m in ms]
 assert all(len(t)==3 for t in triples)
 vs=sorted(set(sum(triples,[])))
 labels=[-1]*12; calls=0
 def mid(a,b,c):
  for x in (a,b,c):
   if (3*x-a-b-c)%P==0:return x
  return None
 def solve():
  nonlocal calls
  calls+=1
  present={x for x in labels if x>=0};allowed={v:universe-present for v in vs if labels[v]<0};centres=set();partial=[]
  for t in triples:
   f=[labels[v] for v in t if labels[v]>=0]
   if len(f)==3:
    c=mid(*f)
    if c is None or c in centres:return False
    centres.add(c)
   elif len(f)==2:partial.append(([v for v in t if labels[v]<0][0],*f))
  if not allowed:return True
  for v,a,b in partial:
   poss={(2*a-b)%P,(2*b-a)%P,((a+b)*7)%P}
   allowed[v]=allowed[v]&{z for z in poss if mid(a,b,z) not in centres}
  v=min(allowed,key=lambda v:(len(allowed[v]),-sum(v in t and any(labels[w]>=0 for w in t) for t in triples)))
  for x in sorted(allowed[v]):
   labels[v]=x
   if solve():return True
   labels[v]=-1
  return False
 for idx,b in enumerate(triples[0]):
  a,c=[v for v in triples[0] if v!=b]
  labels[a],labels[b],labels[c]=0,1,2
  if solve():return labels,calls
  labels[a]=labels[b]=labels[c]=-1
 return None,calls
p=Path('../../w632/models-10.json');rows=[(i,m) for i,m in enumerate(json.loads(p.read_bytes())) if all(x.bit_count()==3 for x in m)]
out=[]
for i,m in rows[:int(sys.argv[1])]:
 lab,calls=find(m);out.append([i,lab,calls])
 if len(out)%50==0:print(len(out),sum(z[1] is not None for z in out),flush=True)
Path('progression-ten.json').write_text(json.dumps(out)+'\n')
print('input',len(out),'with simultaneous distinct midpoints',sum(z[1] is not None for z in out),'search nodes',sum(z[2] for z in out),flush=True)
