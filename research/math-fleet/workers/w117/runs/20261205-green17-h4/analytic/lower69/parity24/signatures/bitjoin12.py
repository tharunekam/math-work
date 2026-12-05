"""Evaluate pairs of half-worlds by exact Python integer bitsets of odd models."""
from pathlib import Path
import sys,json,hashlib,time
d=Path(__file__).resolve().parent;kind=sys.argv[1];fs=d/('full.'+kind+'.txt')
xs=[tuple(map(int,l.split())) for l in fs.read_text().splitlines()];assert all(len(ls)==12 for ls in xs) and len(set(xs))==len(xs)
count=len(xs);worlds=(1<<count)-1;has=[0]*139;local=[]
for i,model in enumerate(xs):
 l=0
 for p in model:has[p]|=1<<i;l|=1<<p
 local.append(l)
rows=[]
for step in range(1,18,2):
 for a in range(278-16*step):
  pos=[a+t*step for t in range(17)];ev=sum(1<<(p//2) for p in pos if p%2==0);odds=0
  for p in pos:
   if p%2:odds|=has[p//2]
  rows.append((a,step,ev,odds))
lost=[count-r[3].bit_count() for r in rows]
raworder=sorted(range(len(rows)),key=lambda j:lost[j],reverse=True)
def filter_rows(m,order):
 left=worlds
 for j in order:
  if m&rows[j][2]==0:
   left &= rows[j][3]
   if not left:break
 return left
start=time.monotonic();blue=[];pairs=0;possible=0;first=[]
for i,m in enumerate(local):
 yes=filter_rows(m,raworder);blue.append(yes)
 if yes:
  possible+=1;pairs+=yes.bit_count()
  if len(first)<4:first.append([i,(yes&-yes).bit_length()-1])
print('all blue rows',len(rows),'blue only pairs',pairs,'distinct evens',possible,'first',first,'seconds',round(time.monotonic()-start,2),flush=True)
# Remove individual genuine cross-red progressions from surviving blue-only pairs.
survive=[];triples={};leftover=0
for i,odds in enumerate(blue):
 e=local[i]
 while odds:
  bit=odds&-odds;odds-=bit;j=bit.bit_length()-1;o=local[j];blocked=None
  for p in xs[i]:
   for v in xs[i]:
    if v<=p or not ((p+v)%2):continue
    mid=(p+v-1)//2
    if (o>>mid)&1:blocked=(2*p,v-p);break
   if blocked:break
  if not blocked:
   for p in xs[j]:
    for v in xs[j]:
     if v<=p or not ((p+v)%2):continue
     mid=(p+v+1)//2
     if (e>>mid)&1:blocked=(2*p+1,v-p);break
    if blocked:break
  if blocked:triples[blocked]=triples.get(blocked,0)+1
  else:
   leftover+=1
   if len(survive)<4:survive.append([i,j])
print('full pairs',leftover,'individual red rows',len(triples),'survivors',survive,flush=True)
receipt={'kind':kind,'catalogue_sha256':hashlib.sha256(fs.read_bytes()).hexdigest(),'patterns':count,'blue_rows':len(rows),'blue_only_pairs':pairs,'blue_only_even':possible,'original_compatible_pairs':leftover,'red_rows':[[a,e,n] for (a,e),n in sorted(triples.items())],'survivors':survive}
(d/('blue-and-red-'+kind+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
