import json,sys,itertools
import numpy as np
from general_tight import P,D,HH,A,AA,EM,sec,span_roster,bs,union,items,projection,loc
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from pathlib import Path
rows=json.load(open('four-classes.json'))
H=HH.astype(np.int16); forms=list(map(int,P)); index={x:i for i,x in enumerate(forms)}
Ain=H[:,[index[a] for a in A]]; alpha=Ain.sum(1)
for r,(L,Y,K,rosters) in enumerate(rows):
 if not int(sys.argv[1])<=r<int(sys.argv[2]):continue
 K=set(K);L=set(L);Y=set(Y);Tknown=K-AA-L-Y;kb=bs(K);fixed=[(span_roster(s),bs(s)) for s in rosters];hb=union(h for h,s in fixed);F=union([*(EM[x] for x in K),*(h&~s for h,s in fixed)]);capk=union(sec(x,y) for x,y in itertools.combinations(K,2));base=[x for x in forms if not (kb|hb|capk)>>x&1 and not EM[x]&(F|hb)]
 def count(m):return H[:,[index[x] for x in items(m)]].sum(1)
 W=4*alpha+count(bs(L))+2*count(bs(Y))+3*count(bs(Tknown)); assert np.all((W-24)%3==0)
 fn=sum((count(h)==13).astype(int) for h,s in fixed)
 known=np.stack([count(bs(K-AA)-0 & ~union(s for h,s in fixed if s>>a&1)) for a in A],axis=1)
 noA=count(bs(Y))+sum((4+sum(x in s for s in rosters))*H[:,index[x]] for x in Tknown)
 fcnt=count(F)
 for p in forms:
  if (kb|hb|capk)>>p&1:continue
  anc=union(sec(p,x) for x in K)
  if anc&(F|hb):continue
  pool=[x for x in base if x!=p and not anc>>x&1 and not sec(p,x)&(F|hb|kb) and not EM[x]&anc]
  if Path("cert-%d-%d.json"%(r,p)).exists():continue
  hp=H[:,index[p]]; ncap=count(bs(pool)); qm=projection(p); qF=union(qm[x] for x in items(F)); qcnt=count(qF)
  # qcnt is valid only on forms containing p, since membership is invariant under quotient.
  n=np.arange(18)[None,:]; s=known[:,:,None]+n[:,None,:]; inside=Ain[:,:,None].astype(bool)
  lo=np.where(inside,np.maximum(0,(s-7)//2),0);hi=np.where(inside,np.minimum(8,s//3),0)
  valid=np.all((lo<=hi)&(inside|(s<=16)),axis=1)
  s0=noA[:,None]+4*n; l0=np.maximum(0,(s0-43)//2);u0=np.minimum(22,s0//4)
  low=lo.sum(1)+l0+fn[:,None]; high=hi.sum(1)+u0+fn[:,None]
  need=(W[:,None]+12*hp[:,None]-24)//3+n
  # All compulsory A-new-T secants are disjoint and disjoint from F.
  resmin=np.maximum(qcnt[:,None],(fcnt[:,None]+2*alpha[:,None]*n+(5-alpha[:,None])*(17-n)+2)//3)
  am=np.where(hp[:,None],(84-resmin)//3,0)
  ok=valid&(l0<=u0)&(am>=0)&(need>=low)&(need<=high+am)&(n<=ncap[:,None])&(17-n<=len(pool)-ncap[:,None])
  assert np.all(ok.any(1))
  # Bounds for all hyperplanes.
  loN=np.where(ok,n,18).min(1); hiN=np.where(ok,n,-1).max(1)
  # Each resource row has RHS 1; point upper bounds follow from footprints.
  R=np.zeros((len(forms),len(pool)),dtype=np.int8)
  for i,t in enumerate(pool):
   for x in items(EM[t]|sec(p,t)|(1<<t)):R[index[x],i]=1
  HP=H[:,[index[x] for x in pool]].astype(np.int8)
  m=np.vstack([R,HP,1-HP]);b=np.concatenate([np.ones(len(forms),dtype=int),hiN,17-loN]);
  nz=(m.sum(1)>0);m=m[nz];b=b[nz]
  ans=linprog(-np.ones(m.shape[1]),A_ub=csr_matrix(m),b_ub=b,bounds=(0,None),method='highs')
  if not ans.success:print(r,p,'ERROR',ans.message,flush=True);continue
  opt=-ans.fun
  if opt<17-1e-7:
   # Exact nonnegative integer dual certificate, rounded up and checked with integers.
   den=1000000;y=np.maximum(0,np.ceil(-ans.ineqlin.marginals*den)).astype(np.int64)
   assert np.min(y@m)>=den and y@b<17*den
   full=np.zeros(len(nz),dtype=np.int64);full[nz]=y
   with open('cert-%d-%d.json'%(r,p),'w') as g:json.dump({'row':r,'p':p,'den':den,'weights':[(int(i),int(full[i])) for i in np.flatnonzero(full)],'cost':int(y@b),'active':[int(t) for t in pool],'pairs':[]},g)
   print(r,p,'EXCLUDED',opt,int(y@b),len(y.nonzero()[0]),flush=True)
  else:print(r,p,'SURVIVE',opt,flush=True)
