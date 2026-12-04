from collections import Counter,defaultdict
from itertools import combinations,product,permutations
from math import gcd
from functools import lru_cache
import json
FACES=((3,4,5),(1,2,5),(0,2,4),(0,1,3))
def norm(v):
 s=next((1 if x>0 else -1 for x in v if x),1)
 return tuple(s*x for x in v),s
def face(q):
 lv=[x for x in (q[0],-q[1],q[2])if x]
 cs=Counter(abs(x)for x in lv)
 if len(lv)==1 or len(lv)==2 and len(cs)>1:return
 if len(lv)==3:
  for col,m in cs.items():
   if m>1 and len({x>0 for x in lv if abs(x)==col})>1:return
 return tuple(sum((1 if x>0 else -1) for x in lv if abs(x)==j)for j in range(1,5))
def locked(edge):
 p=list(range(6))
 def root(x):
  while p[x]!=x:x=p[x]
  return x
 ord=[]
 for ft in FACES:
  lv=[(k,(-1)**i*edge[k])for i,k in enumerate(ft)if edge[k]]
  if len(lv)==2:
   (a,x),(b,y)=lv;ord.append((a,b,(x>0)==(y>0)))
  if len(lv)!=3:continue
  groups=defaultdict(list)
  for k,x in lv:groups[abs(x)].append(k)
  for ns in groups.values():
   for k in ns[1:]:p[root(k)]=root(ns[0])
 pp=[(tuple(sorted((root(a),root(b)))),bad)for a,b,bad in ord]
 return not any(a==b and c for (a,b),c in pp) and not any(p==q and(c or d) for(p,c),(q,d) in combinations(pp,2))
def proj(v,s):
 return (v[0]-v[2]-v[3],v[1]-v[2]-s*v[3])
def cat():
 F={q:v for q in product(range(-4,5),repeat=3) if(v:=face(q))is not None}
 projs=(lambda v:v,lambda v:proj(v,1),lambda v:proj(v,-1))
 ts=[sorted({norm(pr(v))[0]for v in F.values()if any(pr(v))})for pr in projs]
 idx=[{v:i for i,v in enumerate(t)}for t in ts]
 lookup={}
 for q,v in F.items():
  key=[]
  for pr,ix in zip(projs,idx):
   w,sg=norm(pr(v));key.append((1+ix[w])*sg if any(w)else 0)
  lookup[q]=key
 relations=[defaultdict(set)for _ in ts];cnt=0
 for e in product(range(-4,5),repeat=6):
  a,b,c,d,f,g=e
  faces=lookup.get((d,f,g)),lookup.get((b,c,g)),lookup.get((a,c,f)),lookup.get((a,b,d))
  if None in faces or not locked(e):continue
  cnt+=1
  for i,T in enumerate(ts):
   r=[0]*len(T);m=0
   for j,F in enumerate(faces):
    v=F[i]
    if v:k=abs(v)-1;r[k]+=(-1)**j*(1 if v>0 else -1);m|=1<<k
   if any(r):relations[i][norm(r)[0]].add(m)
 return ts,relations,cnt
def brank(rs):
 p={}
 for r in rs:
  while r and r.bit_length() in p:r^=p[r.bit_length()]
  if r:p[r.bit_length()]=r
 return len(p)
def indep(chosen,avail,bad):
 yield chosen
 while avail:
  bit=avail&-avail;avail-=bit;i=bit.bit_length()-1
  yield from indep(chosen|bit,avail&~bad[i],bad)
def qfilter(T,R):
 bad=[0]*len(T);minors=[]
 for i,j in combinations(range(len(T)),2):
  v,w=T[i],T[j];d=abs(v[0]*w[1]-v[1]*w[0]);m=(1<<i)|(1<<j);minors.append((m,d))
  if d==1:bad[i]|=1<<j;bad[j]|=1<<i
 sparse=[(sum((x%2)<<i for i,x in enumerate(r)),ms)for r,ms in R.items()]
 ct=Counter();out=[]
 for m in indep(0,(1<<len(T))-1,bad):
  ct['nounit']+=1
  if gcd(*(d for mask,d in minors if not(mask&~m)))!=1:continue
  ct['primitive']+=1
  rs=[r for r,ms in sparse if not(r&~m) and any(not(k&~m)for k in ms)]
  if brank(rs)==m.bit_count()-2:out.append(m)
 return ct,out
def run():
 ts,rs,n=cat();print('tet',n,[len(t)for t in ts],[len(r)for r in rs],flush=True)
 out=[]
 for i,s in enumerate((1,-1),1):
  ct,ws=qfilter(ts[i],rs[i]);print(s,ct,'rankok',len(ws),Counter(m.bit_count()for m in ws),flush=True);out.append(ws)
 return ts,rs,out
if __name__=='__main__':
 ts,rs,ss=run()
 open('stage1.json','w').write(json.dumps({'ts':ts,'rs':[[(r,sorted(ms))for r,ms in R.items()]for R in rs],'ss':ss},separators=(',',':')))
