"""Transcribed frozen Q physical model; source 213400c.../cleanup/.../triage-upper/port_filter.py and cap-search/any_circuit_search.py."""
from fractions import Fraction
from collections import defaultdict
import json
Q=[(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]
M=[(-4,6),(-2,10),(4,0),(7,9),(9,-1),(11,13),(12,8),(13,7),(14,-4),(16,4),(20,16)]
CORES=[[(5,-1),(8,-4),(7,9),(12,8),(13,7),(16,4),(11,13),(20,16)],[(4,0),(7,9),(12,8),(13,7),(16,4),(11,13),(21,15),(24,12)],[(4,0),(7,9),(12,8),(13,7),(17,3),(52,-32),(11,13),(20,16)],[(4,0),(7,9),(12,8),(13,7),(18,2),(34,-14),(11,13),(20,16)],[(4,0),(7,9),(12,8),(13,7),(19,1),(28,-8),(11,13),(20,16)],[(4,0),(7,9),(12,8),(13,7),(15,5),(-20,40),(11,13)]]
# Fix the last core to the exact upstream eight-arc list.
CORES[-1].append((20,16))
SOURCES=tuple(('s',a) for a in (2,4,10,11,12,13));EXITS=tuple(('e',a) for a in (0,1,4,10,11,12))
IN5=(0,2,3,4,5);OUT5=(0,1,3,4,5)
def fronts(C):
 slots=[{u for e in Q for u in range(C-e[k]-8,-1,-8)} for k in [0,1]]
 nxt={C+8*j-a:C+8*j-b for j in range(80) for a,b in Q}
 up=[C+192,C+184,C+190,C+182];down=[C+191,C+183,C+175]
 stop=set(down)|slots[0];front={}
 for x in [*slots[1],*up]:
  y=x;seen=set()
  while y not in stop:
   assert y not in seen;seen.add(y);y=nxt[y]
  st=('s',up.index(x)+10) if x in up else x
  en=('e',down.index(y)+10) if y in down else y
  if st!=en:front[st]=en
 return slots,front

def motif(s,k):
 if k==-1:return [(a+s if a>=0 else ('s',-a),b+s if b>=0 else ('e',-b)) for a,b in M]
 return [(('s',4),s+6),(('s',2),s+10),(s+9,('e',1)),(s+14,('e',4))]+[(a+s,b+s) for a,b in CORES[k]]

def neutral(es):
 w=defaultdict(Fraction)
 for a,b in es:
  if isinstance(a,int) and isinstance(b,int):w[a+b]+=Fraction(1,b-a)
  elif isinstance(a,int):
   k=b[1];w[2*a+2*k]+=Fraction(1,k);w[2*a-2*k]-=Fraction(1,k)
  else:
   k=a[1];w[2*b+2*k]-=Fraction(1,k);w[2*b-2*k]+=Fraction(1,k)
 return all(v==0 for v in w.values())

def model(C,s,z,k):
 assert C>=26 and C%2==s%2==z%2
 (os,ins),front=fronts(C);es=motif(s,k)
 assert neutral(es)
 mo={a for a,b in es if isinstance(a,int)};mi={b for a,b in es if isinstance(b,int)}
 if not (mo<=os and mi<=ins and z in os-mo):return
 outs,ins=os-mo-{z},ins-mi
 assert len(outs)==len(ins)
 g=front|dict(es)|{z:EXITS[0],EXITS[2]:SOURCES[1]}
 if len(g)!=len(front)+len(es)+2 or len(set(g.values()))!=len(g):return
 nodes=set(g)|set(g.values())|outs|ins|set(SOURCES)|set(EXITS);comp={};heads=[];tails=[]
 for start in sorted(nodes-set(g.values()),key=repr):
  i=len(heads);heads.append(start);p=start
  while True:
   if p in comp:return
   comp[p]=i
   if p not in g:tails.append(p);break
   p=g[p]
 if len(comp)!=len(nodes):return
 starts=[comp[SOURCES[i]] for i in IN5];ends=[comp[EXITS[i]] for i in OUT5]
 if not (len(set(starts))==len(set(ends))==5 and all(heads[c]==SOURCES[i] for i,c in zip(IN5,starts)) and all(tails[c]==EXITS[i] for i,c in zip(OUT5,ends)) and all(tails[comp[a]]==a for a in outs) and all(heads[comp[b]]==b for b in ins)):return
 return dict(C=C,shift=s,sink=z,core=k,tail_labels=sorted(outs),head_labels=sorted(ins),tail_components=[comp[a] for a in sorted(outs)],head_components=[comp[b] for b in sorted(ins)],physical_starts=starts,physical_ends=ends,chain_components=len(heads))
if __name__=='__main__':
 import sys
 for C in map(int,sys.argv[1:]):
  (os,ins),front=fronts(C)
  print(C,len(os),len(ins),max(os|ins),len(front))
  models=[v for k in range(-1,6) for s in range(C%2,C+1,2) for z in sorted(os) if z%2==C%2 and (v:=model(C,s,z,k)) is not None]
  print('models',len(models));open(f'core-models{C}.json','w').write(json.dumps(models))
  open(f'core-raw{C}.txt','w').write(f'{len(os)} {len(ins)}\n'+ ' '.join(map(str,sorted(os)))+'\n'+' '.join(map(str,sorted(ins)))+'\n')
