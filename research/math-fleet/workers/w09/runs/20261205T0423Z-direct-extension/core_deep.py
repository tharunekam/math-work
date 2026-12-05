from core_models import fronts
from collections import Counter
from fractions import Fraction
import json,time,sys
from pathlib import Path

def screen(C):
 (os,hs),_=fronts(C); T=sorted(os); H=sorted(hs); tm={a:i for i,a in enumerate(T)}; hm={a:len(T)+i for i,a in enumerate(H)}; K=len(T)+len(H); full=(1<<K)-1
 rows=[];edges=[];inc=[0]*K
 for l in Path(f'core-rows{C}.txt').read_text().splitlines():
  a=list(map(int,l.split()));e=list(zip(a[1::2],a[2::2])); assert len(e)==a[0] and len(set(u for u,v in e))==len(e) and len(set(v for u,v in e))==len(e) and len(set(u+v for u,v in e))==1 and sum((Fraction(1,v-u) for u,v in e),Fraction())==0
  m=sum((1<<tm[u])+(1<<hm[v]) for u,v in e); rows.append(m); edges.append(e);j=len(rows)-1
  x=m
  while x:
   b=x&-x;x^=b;inc[b.bit_length()-1]|=1<<j
 conflict=[]
 for m in rows:
  z=0;x=m
  while x:
   b=x&-x;x^=b;z|=inc[b.bit_length()-1]
  conflict.append(z)
 allrows=(1<<len(rows))-1
 def availfor(mask):
  av=allrows;x=full^mask
  while x:
   b=x&-x;x^=b;av&=~inc[b.bit_length()-1]
  return av
 def forced(mask,av):
  num=0
  while mask:
   x=mask;best=None;sz=len(rows)+1
   while x:
    b=x&-x;x^=b;poss=inc[b.bit_length()-1]&av;n=poss.bit_count()
    if n<sz:best=poss;sz=n
    if n==0:return None,num,0
   if sz>1:return (mask,av),num,sz
   j=best.bit_length()-1;mask^=rows[j];av&=~conflict[j];num+=1
  return (mask,av),num,0
 models=json.loads(Path(f'core-models{C}.json').read_text()); counts=Counter(); survivors=[]
 for i,m in enumerate(models):
  mask=sum(1<<tm[x] for x in m['tail_labels'])+sum(1<<hm[x] for x in m['head_labels']);av=availfor(mask);state,num,sz=forced(mask,av)
  if state is None:counts['forced_contradiction']+=1;continue
  counts['survivors']+=1;survivors.append((sz,state[1].bit_count(),i,mask,av,num))
 print('screen',C,len(rows),len(models),dict(counts),flush=True)
 # select diverse cases with greatest minimum candidate count and largest survivor row pool.
 survivors.sort(reverse=True)
 old=json.loads(Path(f'core-screen{C}.json').read_text())
 exhausted={(x['core'],x['shift'],x['sink']) for x in old['search'] if x['status']=='EXHAUSTED'}
 chosen=[x for x in survivors if (models[x[2]]['core'],models[x[2]]['shift'],models[x[2]]['sink']) not in exhausted]
 if C==74:
  limited={(x['core'],x['shift'],x['sink']) for x in old['search'] if x['status']=='LIMIT'}
  chosen=[x for x in chosen if (models[x[2]]['core'],models[x[2]]['shift'],models[x[2]]['sink']) in limited]
 print('additional models',len(chosen),flush=True)
 records=[]
 for x in chosen:
  _,_,idx,mask,av,_=x;m=models[idx];memo=set();nodes=0;limit=20000 if C==74 else 4000;selection=[];stop=False
  def go(mask,av):
   nonlocal nodes,stop
   if not mask:return True
   nodes+=1
   if nodes>limit:stop=True;return False
   if mask in memo:return False
   x=mask;sz=len(rows)+1;best=0
   while x:
    b=x&-x;x^=b;p=inc[b.bit_length()-1]&av;n=p.bit_count()
    if n<sz:sz=n;best=p
    if n==0:break
   while best:
    b=best&-best;best^=b;j=b.bit_length()-1;selection.append(j)
    if go(mask^rows[j],av&~conflict[j]):return True
    selection.pop()
    if stop:return False
   memo.add(mask);return False
  ok=go(mask,av);record=dict(core=m['core'],shift=m['shift'],sink=m['sink'],status='DEGREE_COVER' if ok else 'LIMIT' if stop else 'EXHAUSTED',nodes=nodes)
  if ok:
   record['edges']=[e for j in selection for e in edges[j]];record['selected_rows']=[edges[j] for j in selection];print('DEGREE',C,record,flush=True)
  records.append(record)
  if ok:break
 print('search',C,dict(Counter(r['status'] for r in records)),sum(r['nodes'] for r in records),flush=True)
 Path(f'core-deep{C}.json').write_text(json.dumps(dict(C=C,rows=len(rows),models=len(models),counts=counts,search=records),indent=2)+'\n')
for C in map(int,sys.argv[1:]):screen(C)
