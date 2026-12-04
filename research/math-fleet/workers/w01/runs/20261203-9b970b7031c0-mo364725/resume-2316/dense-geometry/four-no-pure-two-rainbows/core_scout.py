from orbit_structure import *
from collections import defaultdict
def supp(v):return tuple(i for i,x in enumerate(v)if x)
def core(i,j,k):
 ids={i,j,k}
 return sum(1<<t for t,v in enumerate(U)if (set(supp(v))==ids and len(ids)==3) or (set(supp(v))=={i,j} and max(map(abs,v))==2)or (supp(v) in [(i,),(j,)] and max(map(abs,v))==3))
def cores(m):
 return [(i,j,k)for i,j in combinations(range(4),2) for k in range(4) if k not in (i,j)and not(core(i,j,k)&~m)]
def selected_rel_for_core(v,C):
 ids=[i for i,x in enumerate(v)if x]
 if len(ids)!=4 or max(map(abs,v))!=1:return False
 for i,j,k in C:
  for a,b in [(i,j),(j,i)]:
   vs=[U[t]for t in ids]
   if (sum(supp(w)==(a,) and w[a]==3 for w in vs)==1 and sum(abs(w[a])==1 and abs(w[b])==2 for w in vs)==1 and sum(set(supp(w))=={i,j,k}for w in vs)==2):return True
 return False
def run():
 o=json.load(open('integral-reps.json'));cnt=Counter();left=[]
 for m in o:
  C=cores(m); good=[];bad=[]
  for v,fs in r['rs'][0]:
   if any(not(f&~m)for f in fs):
    bp=sum((x%2)<<i for i,x in enumerate(v))
    (bad if selected_rel_for_core(v,C) else good).append(bp)
  cnt[len(C),brank(good)<m.bit_count()-4]+=1
  if brank(good)>=m.bit_count()-4:left.append(m)
 print(cnt,'left',len(left))
 print('shapesamples',[(m,display(m))for m in sorted(left,key=int.bit_count)[:5]])
 open('core-left.json','w').write(json.dumps(left))
if __name__=='__main__':run()
