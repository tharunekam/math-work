import json
from collections import Counter
from check_group_data import gap
from pathlib import Path
root=Path(__file__).resolve().parent.parent
records=[json.loads(l) for l in (root/'group-refs-witness.jsonl').read_text().splitlines()]
def getw(r,d):
 a,c=r['lower'];h,w=[t-s+1 for t,s in zip(r['upper'],r['lower'])]
 return [[r['us'][i]*r['vs'][j]*gap(r['g'],d,a+i,c+j) for j in range(w)] for i in range(h)]
def oneline(x):
 t=0
 for z in reversed(x):
  t+=z
  if t<0:return False
 return True
def modes(W):
 if all(oneline(row) for row in W):return 'row'
 if all(oneline(col) for col in zip(*W)):return 'col'
 return 'joint'
def direct(W):
 h=len(W);w=len(W[0]);t=0
 # Greedily assign one entire upper cone of positive donors to a total chain of deficits.
 donors={(i,j):v for i,r in enumerate(W) for j,v in enumerate(r) if v>0}
 debts=[(i,j,-v) for i,r in enumerate(W) for j,v in enumerate(r) if v<0]
 if not debts:return 'pos',0
 M=max(i for i,j,x in debts);N=max(j for i,j,x in debts)
 C=[(p,x) for p,x in donors.items() if p[0]>=M and p[1]>=N]
 if sum(x for _,x in C)>=sum(x for i,j,x in debts):return 'single',len(C)
 for order in [lambda x: (-sum(x[:2]),-x[1]),lambda x:(-x[1],-x[0]),lambda x:(-x[0],-x[1]),lambda x:-x[2]]:
  D=donors.copy();edges=[]
  for i,j,x in sorted(debts,key=order):
   C=sorted([(p,v) for p,v in D.items() if p[0]>=i and p[1]>=j],key=lambda kv: (-kv[1],sum(kv[0])))
   for p,v in C:
    x-=v;del D[p];edges.append((p,(i,j)))
    if x<=0:break
   if x>0:break
  else:return 'bins',len(edges)
 return 'need',0
if __name__=='__main__':
 counts=Counter();profile=Counter();jointmax=[]
 for ix,r in enumerate(records):
  if r['method']!='degree' or ix in (404,405,424,425) or ix>=443:continue
  for d in range(2,3*r['g']+1):
   W=getw(r,d)
   if all(v>=0 for line in W for v in line):continue
   md=modes(W);typ,num=direct(W);counts[md,typ]+=1
   if md=='joint':profile[typ]+=num;jointmax.append((typ,num,ix,d))
 print(counts,profile,sorted(jointmax,reverse=True)[:5])
