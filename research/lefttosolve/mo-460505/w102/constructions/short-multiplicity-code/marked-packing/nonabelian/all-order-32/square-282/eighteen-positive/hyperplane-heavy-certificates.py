"""Produce integer Farkas witnesses for the compulsory hyperplane counts of remaining weight-three marks."""
from pathlib import Path
from itertools import combinations
import argparse,hashlib,json,warnings
from scipy.optimize import OptimizeWarning
warnings.filterwarnings("ignore",category=OptimizeWarning,message="Unrecognized options.*")
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack,eye
P=3**np.arange(7);V=np.array([[(n//k)%3 for k in P]for n in range(2187)],dtype=np.int16)
C=np.minimum(np.arange(2187),((-V)%3)@P);R=np.array([n for n in range(1,2187)if C[n]==n]);INC=(V[R]@V.T%3==0)
def rem(a,b):return [int(C[((V[a]+V[b])%3)@P]),int(C[((V[a]-V[b])%3)@P])]
def restrictions(pool,z,K,Q):
 n=len(K);missing=39-n;wt=np.array([4]*5+[1]*13+[3]*(n-18));where=INC[:,K]
 incidence=np.array([[p in b for p in K]for b in Q],dtype=int);fd=where.astype(int)@incidence.T
 assert np.all(np.isin(fd,[0,1,2,4]));internal=(fd==4);known=internal.sum(axis=1);c=internal@incidence;localmax=c[:,:5].sum(axis=1)
 zs=INC[:,z].astype(int);base=where.sum(axis=1);W=where@wt;assert np.all(W%3==0)
 lost=(fd==1)@incidence;debt=np.maximum(2-fd,0)@incidence;val=3*wt;miss=38-9*wt
 extmax=np.where(where,100,miss+2*val-debt).min(axis=1)
 old={o for q in Q for a,b in combinations(q,2)for o in rem(a,b)}
 axes={o:min(o,*rem(o,z))for o in old};ordax=np.zeros(len(R),dtype=np.int16)
 for i in np.flatnonzero(zs):ordax[i]=len({axes[o] for o in old if INC[i,o]})
 pzmax=zs*((84-ordax)//3);A=INC[:,pool];capacity=A.sum(axis=1)
 lo=np.full(len(R),missing+1);hi=np.full(len(R),-1)
 for t in range(missing+1):
  N=base+t;total=(W+3*t)//3+4*zs-8
  lower=np.maximum(c,(N[:,None]-1-miss-val+lost+1)//2)*where
  other=np.maximum(0,(N-20)//2);pzmin=zs*np.maximum(0,(N-35)//3)
  # The two maximum pairs whose hosts are still unspecified may supply one extra
  # maximum incidence apiece beyond a generic single-maximum host.
  minN=np.maximum.reduce((known,(lower.sum(axis=1)+t*other+3)//4,known+lower[:,:5].sum(axis=1)-localmax-(10-len(Q)),total-pzmax))
  maxN=np.minimum((N*(N-1))//12,total-pzmin)
  ok=(N<=extmax)&((missing==t)|(N<=29))&(t<=capacity)&(missing-t<=len(pool)-capacity)&(W+3*t+12*zs<=75)&np.all(lower<=val,axis=1)&(other<=9)&(minN<=maxN)&(pzmin<=pzmax)
  lo[ok]=np.minimum(lo[ok],t);hi[ok]=np.maximum(hi[ok],t)
 return A.astype(np.int32),lo,hi,missing
def make_bound_matrix(A,lo,hi,need):
 D=A.shape[1];one=csr_matrix(np.ones((1,D),dtype=np.int32));a=csr_matrix(A)
 mat=vstack((a,-a,one,-one,eye(D,format='csr',dtype=np.int32)),format='csr')
 return mat,np.concatenate((hi,-lo,[need,-need],np.ones(D,dtype=int))).astype(np.int64)
def certify(A,lo,hi,need):
 void=np.flatnonzero(lo>hi)
 if len(void):return dict(empty=int(void[0]))
 B,rhs=make_bound_matrix(A,lo,hi,need)
 # Scale a separating inequality to have strictly negative right side.
 dual=linprog(np.ones(B.shape[0]),A_ub=vstack((-B.T,csr_matrix(rhs[None,:])),format='csr'),b_ub=np.r_[np.zeros(B.shape[1]),-1.0],bounds=(0,None),method='highs',options={'threads':1,'parallel':False})
 if not dual.success:return dict(numeric_solver_status=dual.status)
 for factor in (100,1000,10000,1000000,100000000):
  y=np.maximum(np.rint(dual.x*factor).astype(np.int64),0)
  # Repair rounding on each nonnegative indicator coefficient with its genuine
  # upper-bound inequality x_j ≤ 1, paying its exact unit right side.
  coeff=B.T@y;y[-A.shape[1]:]+=np.maximum(-coeff,0);right=int(rhs@y)
  if right<0:
   assert (B.T@y).min()>=0;g=int(np.gcd.reduce(y));y//=g
   return dict(rows=[[int(i),int(y[i])]for i in np.flatnonzero(y)],rhs=int(rhs@y))
 raise ValueError('finite dual rounded without strict separation; increase scale')
def source(i,model,d,layouts):
 src,j,w,z,n,m,*pool=d;row=model[src];orig=row[2:20];Q=[[orig[k]for k in b]for b in layouts[j]['blocks']]+[row[20:24],row[24:28]]
 K=orig+sorted(set(row[20:28])-set(orig));assert len(K)==n and len(pool)==m and len(Q)==10
 A,lo,hi,need=restrictions(pool,z,K,Q);cert=certify(A,lo,hi,need)
 return dict(index=i,source=src,pivot=z,domain_sha256=hashlib.sha256((' '.join(map(str,d))+'\n').encode()).hexdigest(),**cert)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('start',type=int);p.add_argument('stop',type=int);p.add_argument('output',type=Path);a=p.parse_args()
 models=[list(map(int,s.split()))for s in Path('twelve-pair-sections.tsv').read_text().splitlines()];L=json.loads(Path('signed-subsystems.json').read_bytes())
 ds=Path('twelve-pivot-domains.tsv').read_text().splitlines()
 with a.output.open('w')as f:
  for i in range(a.start,min(a.stop,len(ds))):
   print(json.dumps(source(i,models,list(map(int,ds[i].split())),L),separators=(',',':')),file=f,flush=True)
