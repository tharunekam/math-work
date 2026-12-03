"""Rigorous dyadic multiscale pair-budget upper bound. LP only proposes dual prices."""
import argparse
from itertools import combinations_with_replacement
import numpy as np
from height3_windows import patterns,diffs
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from math import isqrt

def model(s,W,base,shift=0):
 d=1<<base
 residual={sum(q) for k in range(3) for q in combinations_with_replacement([1<<i for i in range(s+1)],k)}
 pos={j for e in residual for j in range((shift-e)//d,(shift-e+W-1)//d+1)};ks=sorted(pos);imap={v:i for i,v in enumerate(ks)}
 a=np.zeros((len(ks),d+1),dtype=np.int16)
 for e in residual:
  l=shift-e;t=l+W
  for j in range(l//d,(t-1)//d+1):
   i=imap[j];a[i,max(0,l-j*d)]+=1;a[i,min(d,t-j*d)]-=1
 a=np.cumsum(a[:,:-1],axis=1,dtype=np.int32)
 pats=patterns(min(s,base+2),d);D=diffs(s);cuts=(128,256) if d>256 else (128,);cuts=tuple(x for x in cuts if x<d)
 cl={}
 for pat in pats:
  end=d-pat[-1];v=sum(a[:,u:u+end] for u in pat).max(axis=1)
  ds=[v-u for i,u in enumerate(pat) for v in pat[i+1:]]
  key=(len(pat),)+tuple(sum(z<c for z in ds) for c in cuts)
  if key in cl:np.maximum(cl[key],v,out=cl[key])
  else:cl[key]=v
 # Leaf distributions over cardinalities with exact optimum weight per positional bin.
 # Internal blocks only retain their expected cardinality; Jensen polygon below supplies
 # each summed pair budget via max_k{ k*x-k*(k+1)/2 } = convex envelope of choose(x,2).
 var=[];score=[];bounds=[]
 def add(sc=0,bound=(0,None)):
  idx=len(var);var.append(idx);score.append(sc);bounds.append(bound);return idx
 leaf={j:[(key,add(-int(va[i]),(0,1))) for key,va in cl.items() if va[i]>0] for i,j in enumerate(ks)}
 rows=[];rhs=[];eq=[];erhs=[]
 def row(entry,v=0):rows.append(entry);rhs.append(v)
 for j,lst in leaf.items():row([(v,1) for k,v in lst],1)
 for l,c in enumerate(cuts):row([(v,k[l+1]) for lst in leaf.values() for k,v in lst if k[l+1]],2*(c-1-len([x for x in D if x<c])))
 row([(v,k[0]*(k[0]-1)//2) for lst in leaf.values() for k,v in lst if k[0]>1],2*(d-1-len([x for x in D if x<d])))
 curr={}
 for j,lst in leaf.items():
  m=add();eq.append([(m,1)]+[(v,-k[0]) for k,v in lst]);erhs.append(0);curr[j]=m
 for lev in range(base+1,s+4):
  nxt={};pps=[];w=1<<lev; cap=2*(w-1-len([x for x in D if x<w])); maxk=min(70,(1+isqrt(1+8*cap))//2)
  for z in sorted({j//2 for j in curr}):
   m=add();eq.append([(m,1)]+[(curr[j],-1) for j in (2*z,2*z+1) if j in curr]);erhs.append(0);nxt[z]=m
   p=add();pps.append(p)
   for k in sorted(set(list(range(min(maxk,12)+1))+list(range(16,maxk+1,8))+[maxk])):
    row([(m,k),(p,-1)],k*(k+1)//2)
  row([(p,1) for p in pps],cap);curr=nxt
 nv=len(var)
 def mat(R):
  rr=[];cc=[];vv=[]
  for i,r in enumerate(R):
   for j,v in r:rr.append(i);cc.append(j);vv.append(v)
  return coo_matrix((vv,(rr,cc)),shape=(len(R),nv)).tocsr()
 A=mat(rows);E=mat(eq);r=linprog(score,A_ub=A,b_ub=rhs,A_eq=E,b_eq=erhs,bounds=bounds,method='highs')
 return -r.fun,len(ks),len(var),len(rhs)

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('s',type=int);p.add_argument('w',type=int);p.add_argument('base',type=int);p.add_argument('--shift',type=int,default=0);a=p.parse_args();print(a.s,a.w,model(a.s,a.w,a.base,a.shift),flush=True)
