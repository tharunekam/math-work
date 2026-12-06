from hybrid import R,V,J,C,opts
from itertools import combinations,product
from math import prod
from fractions import Fraction
import json,numpy as np
from glob import glob
from pathlib import Path

def verify(record):
 p=record['parity'];u=tuple(record['U']);U=frozenset(u);free=set(record['free']);k=record['k'];bases=(0,3) if p==0 else (1,2,4,5)
 P=list(map(frozenset,combinations(u,2)));H=[frozenset(s) for n in range(3,7) for s in combinations(u,n)];W=P+H
 D2=[(i,j) for i,j in combinations(range(15),2) if not P[i]&P[j]];D3=[(i,j,l) for i,j,l in combinations(range(15),3) if len(P[i]|P[j]|P[l])==6];assert len(D2)==45 and len(D3)==15
 # Derive capacities by subtracting lost incidences from baseline, independently of primary.
 caps={}
 for s in W:
  d=prod(s&free);r,t=R[s];v=[r*d,r*d,t*d]
  if s&free:
   for row in J.get(tuple(sorted(s)),[]):
    x=row[2] if s<=free else row[3][str(next(iter(s&free)))];indices=(0,1) if row[1]==1 else (2,)
    for i in indices:v[i]-=d-max(x[b][i] for b in bases)
  assert all(x>=0 for x in v);caps[s]=v
 states=((np.arange(1<<15,dtype=np.int64)[None,:]>>np.arange(15,dtype=np.int64)[:,None])&1)
 ca=np.array([caps[s][0] for s in P])[:,None]+np.array([caps[s][2] for s in P])[:,None]*states
 cb=np.array([caps[s][1] for s in P])[:,None]+np.array([caps[s][2] for s in P])[:,None]*(1-states)
 T=sorted((U-free)&({7,13,19,23,29} if p==0 else {7,13,29}));table={tuple(r['loss']):r for r in record['rows']}
 for loss,row in table.items():
  G=[{q:(q*q-max(sum(z[2][b][i] for z in J[q,]) for b in bases) if q in free else q) for q in u} for i in (0,1)]
  for q,o in zip(T,loss):
   if o:G[o-1][q]-=1
  a,b=[{s:prod(g[q] for q in s) for s in [U]+W} for g in G];N=a[U]+b[U];assert 256*N<2**63
  for i,grid in enumerate((a,b)):
   for W4 in map(frozenset,combinations(u,4)):
    den=prod(G[i][q] for q in W4);assert sum((caps[s][i]+caps[s][2])*(den//grid[s]) for s in W if s<=W4)<den
  base=np.zeros(1<<15,dtype=np.int64)
  for i,s in enumerate(P):base+=ca[i]*(a[U]//a[s])+cb[i]*(b[U]//b[s])
  for i,j in D2:base-=ca[i]*ca[j]*(a[U]//a[P[i]]//a[P[j]])+cb[i]*cb[j]*(b[U]//b[P[i]]//b[P[j]])
  for i,j,l in D3:base+=ca[i]*ca[j]*ca[l]+cb[i]*cb[j]*cb[l]
  high={}
  for s in H:
   x,y,t=caps[s];pa=np.full(base.shape,a[U]//a[s],dtype=np.int64);qb=np.full(base.shape,b[U]//b[s],dtype=np.int64)
   for i,w in enumerate(P):
    if not s&w:pa-=ca[i]*(a[U]//a[s]//a[w]);qb-=cb[i]*(b[U]//b[s]//b[w])
   assert pa.min()>0 and qb.min()>0
   high[s]=(x*pa+(y+t)*qb,(x+t)*pa+y*qb)
  dp=np.array([base])
  for s in H:
   h=high[s];one=np.maximum(*h);n=len(dp)
   if len(s)==3:
    t=U-s
    if tuple(sorted(s))>tuple(sorted(t)):continue
    w=high[t];one=np.maximum(one,np.maximum(*w));a0,b0,c0=caps[s];a1,b1,c1=caps[t]
    both=np.maximum.reduce([h[i]+w[j]-(a0+i*c0)*(a1+j*c1)-(b0+(1-i)*c0)*(b1+(1-j)*c1) for i,j in product(range(2),repeat=2)])
    v=np.full((n+2,len(base)),-(1<<60),dtype=np.int64);v[:n]=dp;v[1:n+1]=np.maximum(v[1:n+1],dp+one);v[2:]=np.maximum(v[2:],dp+both)
   else:
    v=np.full((n+1,len(base)),-(1<<60),dtype=np.int64);v[:n]=dp;v[1:]=np.maximum(v[1:],dp+one)
   dp=v[:k+1]
  assert N==row['N'] and N-int(dp[k].max())==row['survive'],(p,u,loss)
 # Enumerate all original scenarios, not antichain.
 lower=Fraction(1)
 for b,c in ([(0,3)] if p==0 else [(1,4),(2,5)]):
  for ts in product(*(C[q,b,c] for q in T)):
   available=[r for r in table if any(all(o in opts[t[i]] for o,t in zip(r,ts)) for i in (0,1))]
   assert available
   lower=min(lower,max(Fraction(table[r]['survive'],table[r]['N']) for r in available))
 assert lower==Fraction(record['minimum'])>0
 print('VERIFIED',p,u,tuple(sorted(free)),lower,len(table),flush=True)
 return len(table)
if __name__=='__main__':
 records=[r for f in glob('hybrid_[0-9]*.json')+['hybrid_two.json'] for r in json.load(open(f)) if Fraction(r['minimum'])>0]
 assert len(records)==15 and len({(r['parity'],tuple(r['U'])) for r in records})==15
 n=sum(map(verify,records));print('rows',n,'endpoints',n*32768,flush=True)
 Path('positive_hybrid.json').write_text(json.dumps(sorted(records,key=lambda r:(r['parity'],r['U'])),sort_keys=True,separators=(',',':'))+'\n')
