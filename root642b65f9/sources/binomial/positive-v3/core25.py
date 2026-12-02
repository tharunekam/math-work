#!/usr/bin/env python3
"""Deterministic second-stage residue join, plus optional reduced-basis generation."""
from collections import defaultdict,Counter
from math import comb,gcd
import argparse,json,sys
from pathlib import Path

def stages(data):
 sys.path.insert(0,str(data));from modular_core import decode,half_states
 c=json.loads((data/'modular-core358.json').read_bytes());m=json.loads((data/'modular-residual-basis.json').read_bytes());W=[comb(147,i) for i in range(74)];T,f=0,1
 for _ in range(147):T,f=f,T+f
 assert c['core']==[i for i,weight in enumerate(W) if weight%c['q']] and c['remaining']==[i for i,weight in enumerate(W) if not weight%c['q']]
 assert m['remaining']==c['remaining'] and m['modulus']==c['q']
 w=m['weights'];assert w==[W[i]//c['q'] for i in m['remaining']] and gcd(*w)==1
 q2=33274;active=[i for i,k in enumerate(w) if k%q2];rest=[i for i,k in enumerate(w) if not k%q2];a=[m['remaining'][i] for i in active];rr=[m['remaining'][i] for i in rest];ww=[w[i]//q2 for i in rest];assert a==list(range(11,21)) and gcd(*ww)==1
 parents=defaultdict(list)
 for code in c['rows_as_base5_codes']:
  x=decode(code,len(c['core']));n=T-sum(W[i]*v for i,v in zip(c['core'],x,strict=True));assert n%c['q']==0;U=n//c['q'];parents[U%q2].append((code,U,sum(map(abs,x)),sum(z%2 for z in x)))
 k=len(a)//2;ft=defaultdict(list)
 for z,code in half_states([w[i]%q2 for i in active[:k]],q2):ft[z].append(code)
 ht=half_states([w[i]%q2 for i in active[k:]],q2)
 def rows():
  for residue,group in sorted(parents.items()):
   for z,c1 in ht:
    for c0 in ft.get((residue-z)%q2,[]):
     code=c0*5**(len(a)-k)+c1;v=decode(code,len(a));s=sum(w[i]*x for i,x in zip(active,v,strict=True));cost=sum(map(abs,v));od=sum(x%2 for x in v)
     for parent,U,pc,po in group:assert (U-s)%q2==0;yield parent,code,pc+cost,po+od,(U-s)//q2
 return c['core']+a,rr,ww,rows

def create_basis(w,ids,out):
 from fpylll import IntegerMatrix,LLL,BKZ
 from exact_cvp import orthogonal_rows,dot,determ
 def egcd(a,b):
  x,y=1,0;z,t=0,1
  while b:q,r=divmod(a,b);a,b=b,r;x,y=y,x-q*y;z,t=t,z-q*t
  return a,x,z
 r=[1]+[0]*(len(w)-1);g=w[0];K=[]
 for i,val in enumerate(w[1:],start=1):
  gg,u,v=egcd(g,val);k=[val//gg*x for x in r];k[i]-=g//gg;K.append(k);r=[u*x for x in r];r[i]+=v;g=gg
 assert g==1;Z=IntegerMatrix.from_matrix(K);LLL.reduction(Z);BKZ.reduction(Z,BKZ.Param(block_size=38,max_loops=4));K=[list(z) for z in Z];D,H=orthogonal_rows(K)
 for i in range(len(K)-1,-1,-1):
  y=-(2*dot(r,H[i])+D[i+1])//(2*D[i+1]);r=[x+y*z for x,z in zip(r,K[i])]
 assert dot(w,r)==1 and abs(determ(K+[r]))==1 and all(dot(w,k)==0 for k in K)
 out.write_text(json.dumps({'remaining':ids,'weights':w,'bezout':r,'kernel':K},separators=(',',':'))+'\n')

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--data',type=Path,required=True);p.add_argument('--create-basis',type=Path);args=p.parse_args();core,ids,w,rows=stages(args.data);hist=Counter((c,o) for _,_,c,o,_ in rows());print('classes',sum(hist.values()),'costs',dict(sorted(Counter({c:sum(v for (cc,oo),v in hist.items() if cc==c) for c,o in hist}).items())));print('core',core)
 if args.create_basis:create_basis(w,ids,args.create_basis)
