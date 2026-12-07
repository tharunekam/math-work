"""Check every physical half and its exact polarizations on an original independence section."""
import json,sys, hashlib
from math import gcd
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from verify_lower_independence_slabs import clipped_generators
from verify_deficient_cover import PINS,read

def verify(data):
 flag=data['flag'];cap=F(data['cap'])
 assert 0<cap<=F(2,5)
 original=read('sharp-joins-'+str(flag)+'.json',PINS[flag])
 vs,neighbors=clipped_generators(original,cap.numerator,cap.denominator)
 V=np.asarray(vs,np.int64);S=V.sum(axis=1);N,n=V.shape;assert n==12 and N==data['rays']
 A=np.array([[r>>i&1 for i in range(n)]for r in neighbors],np.int64)
 assert A.shape==(12,12) and np.array_equal(A.T,A) and np.trace(A)==0
 Z=sum(h for h,*_ in data['lottery']);M=int(S.max());assert 2500*M*M<2**63 and 8*Z*M*M<2**63
 def select(order):
  assert sorted(order)==list(range(n))
  a=2*V[:,order];prefix=np.cumsum(a,axis=1)-a
  return np.minimum(a,np.maximum(0,S[:,None]-prefix))[:,np.argsort(order)]
 fields=[]
 for h,o,v,t in data['lottery']:
  assert type(h) is int and h>0 and type(t) is int and 0<=t<=100
  Y,Z2=select(o),select(v)
  before=np.einsum('ij,ij->i',Y,Y@A);after=np.einsum('ij,ij->i',Z2,Z2@A)
  y=np.where((2500*(before-after)>4*t*S*S)[:,None],Z2,Y)
  assert np.all((0<=y)&(y<=2*V)) and np.array_equal(y.sum(axis=1),S)
  fields.append((h,y,y@A))
 a,b=0,1;count=0;arg=None
 for l in range(0,N,36):
  u=min(N,l+36)
  E=sum(h*(y[l:u]@dy[l:].T)for h,y,dy in fields)
  D=8*Z*S[l:u,None]*S[None,l:]
  for k in range(u-l):
   # Every multiplication below uses Python integers, including the winning ratio.
   aa,bb=E[k,k:].tolist(),D[k,k:].tolist()
   for j,(e,d) in enumerate(zip(aa,bb)):
    if e*b>a*d:a,b=e,d;arg=l+k,l+k+j
   count+=len(aa)
 ratio=F(a,b)
 assert count==N*(N+1)//2 and ratio<F(1,50) and arg is not None
 return {'flag':flag,'cap':str(cap),'source_sha256':PINS[flag],'original_rays':len(original['extremeRays']),
  'clipped_rays':N,'normalized_ray_sha256':hashlib.sha256(json.dumps(vs,separators=(',',':')).encode()).hexdigest(),
  'policies':len(fields),'weight_sum':Z,'polarizations':count,'max_unordered':str(ratio),'attaining_pair':arg}
if __name__=='__main__':
    here=Path(__file__).resolve().parent
    packets=json.loads((here/'enlarged-independence-lotteries.json').read_text())
    receipts=[verify(row) for row in packets]
    print(json.dumps(receipts,indent=2))
