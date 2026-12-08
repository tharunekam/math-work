import json,sys,itertools
import numpy as np
from general_tight import P,D,HH,A,AA,EM,sec,span_roster,bs,union,items,projection,loc
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from pathlib import Path
rows=json.load(open('four-classes.json'))
H=HH.astype(np.int16); forms=list(map(int,P)); index={x:i for i,x in enumerate(forms)}
Ain=H[:,[index[a] for a in A]]; alpha=Ain.sum(1)
excluded={1:{601,637,1002,1029,1047,1060,1083,1135,1153,1237,763,772,1549,1576},3:{840,885}}
for r,(L,Y,K,rosters) in enumerate(rows):
 if not int(sys.argv[1])<=r<int(sys.argv[2]):continue
 K=set(K);L=set(L);Y=set(Y);Tknown=K-AA-L-Y;kb=bs(K);fixed=[(span_roster(s),bs(s)) for s in rosters];hb=union(h for h,s in fixed);F=union([*(EM[x] for x in K),*(h&~s for h,s in fixed)]);capk=union(sec(x,y) for x,y in itertools.combinations(K,2));base=[x for x in forms if not (kb|hb|capk)>>x&1 and not EM[x]&(F|hb)]
 def count(m):return H[:,[index[x] for x in items(m)]].sum(1)
 W=4*alpha+count(bs(L))+2*count(bs(Y))+3*count(bs(Tknown)); assert np.all((W-24)%3==0)
 fn=sum((count(h)==13).astype(int) for h,s in fixed)
 known=np.stack([count(bs(K-AA)&~union(s for h,s in fixed if s>>a&1)) for a in A],axis=1)
 noA=count(bs(Y))+sum((4+sum(x in s for s in rosters))*H[:,index[x]] for x in Tknown)
 fcnt=count(F)
 for p in forms:
  if (r,p) not in {(1,1207),(1,1783),(1,1875),(1,2119),(6,2001),(9,1252),(19,858)}:continue
  if (kb|hb|capk)>>p&1:continue
  anc=union(sec(p,x) for x in K)
  if anc&(F|hb):continue
  pool=[x for x in base if x!=p and not anc>>x&1 and not sec(p,x)&(F|hb|kb) and not EM[x]&anc]
  if Path('cert-%d-%d.json'%(r,p)).exists():continue
  hp=H[:,index[p]];ncap=count(bs(pool));qm=projection(p);qF=union(qm[x] for x in items(F));qcnt=count(qF)
  n=np.arange(18)[None,:];s=known[:,:,None]+n[:,None,:];inside=Ain[:,:,None].astype(bool)
  lo=np.where(inside,np.maximum(0,(s-7)//2),0);hi=np.where(inside,np.minimum(8,s//3),0)
  valid=np.all((lo<=hi)&(inside|(s<=16)),axis=1)
  s0=noA[:,None]+4*n;l0=np.maximum(0,(s0-43)//2);u0=np.minimum(22,s0//4)
  low=lo.sum(1)+l0+fn[:,None];high=hi.sum(1)+u0+fn[:,None]
  need=(W[:,None]+12*hp[:,None]-24)//3+n
  resmin=np.maximum(qcnt[:,None],(fcnt[:,None]+2*alpha[:,None]*n+(5-alpha[:,None])*(17-n)+2)//3)
  am=np.where(hp[:,None],(84-resmin)//3,0)
  ok=valid&(l0<=u0)&(am>=0)&(need>=low)&(need<=high+am)&(n<=ncap[:,None])&(17-n<=len(pool)-ncap[:,None])
  if not np.all(ok.any(1)):
   print(r,p,'EMPTY_QUOTA',int(P[np.flatnonzero(~ok.any(1))[0]]),flush=True);continue
  loN=np.where(ok,n,18).min(1);hiN=np.where(ok,n,-1).max(1)
  R=np.zeros((len(forms),len(pool)),dtype=np.int8)
  for i,t in enumerate(pool):
   for x in items(EM[t]|sec(p,t)|(1<<t)):R[index[x],i]=1
  HP=H[:,[index[x] for x in pool]].astype(np.int8)
  m=np.vstack([R,HP,1-HP]);b=np.concatenate([np.ones(len(forms),dtype=int),hiN,17-loN]);nn=len(pool)
  budget=200;visits=0;tree=[];nsol=0
  def solve(sel,omit):
   nonlocal_dummy=0
   bb=b-m[:,sel].sum(1) if sel else b.copy();left=[i for i in range(nn) if i not in sel and i not in omit];goal=17-len(sel)
   neg=np.flatnonzero(bb<0)
   if len(neg):return ('neg',int(neg[0]))
   # Remove candidates with a coefficient in any exhausted row. Such columns have X=0 necessarily.
   zeros=bb==0
   force=[i for i in left if m[zeros,i].any()];left=[i for i in left if i not in force]
   if not left:return ('empty',force) if goal>0 else ('live',None)
   if goal<=0:return ('live',None)
   mm=m[:,left];nz=mm.sum(1)>0;ans=linprog(-np.ones(len(left)),A_ub=csr_matrix(mm[nz]),b_ub=bb[nz],bounds=(0,None),method='highs')
   if not ans.success:raise RuntimeError(ans.message)
   opt=-ans.fun
   if opt<goal-1e-7:
    den=1000000;y=np.maximum(0,np.ceil(-ans.ineqlin.marginals*den)).astype(np.int64);assert np.min(y@mm[nz])>=den and y@bb[nz]<goal*den
    full=np.zeros(len(nz),dtype=np.int64);full[nz]=y
    return ('dual',{'den':den,'weights':[(int(i),int(full[i])) for i in np.flatnonzero(full)],'cost':int(y@bb[nz]),'forced':force})
   return ('branch',(opt,left,ans.x,force))
  def dfs(sel,omit,depth=0):
   global visits
   visits+=1
   if visits>budget:return {'deferred':True}
   typ,val=solve(sel,omit)
   if typ=='neg':return {'neg':val}
   if typ=='empty':return {'empty':val}
   if typ=='dual':return {'dual':val}
   if typ=='live':return {'live':True}
   opt,left,x,force=val
   # Branch on fractional variable closest to half; high incidence tie-break.
   i=left[min(range(len(left)),key=lambda j:(abs(x[j]-.5),left[j]))]
   print('BRANCH',r,p,visits,depth,opt, pool[i],flush=True)
   return {'branch':i,'forced':force,'one':dfs(sel+[i],omit+force,depth+1),'zero':dfs(sel,omit+force+[i],depth+1)}
  tree=dfs([],[])
  def closed(t):return ('dual'in t or 'neg'in t or 'empty'in t or ('branch'in t and closed(t['one']) and closed(t['zero'])))
  print('RESULT',r,p,visits,closed(tree),flush=True)
  if closed(tree):json.dump({'row':r,'p':p,'active':pool,'tree':tree},open('branch-%d-%d.json'%(r,p),'w'))
