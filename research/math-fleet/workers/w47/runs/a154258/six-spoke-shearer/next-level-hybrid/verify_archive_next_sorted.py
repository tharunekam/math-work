"""Independent expanded matching and max-plus DP replay for the next-level hybrid bound."""
from hybrid_next import R,V,J,single,C,opts
from itertools import combinations,product
from math import prod
from fractions import Fraction
import json,numpy as np,sys

def verify(record):
 p=record['parity'];u=tuple(record['U']);U=frozenset(u);free=set(record['free']);k=record['k'];assert k==20+p
 P=list(map(frozenset,combinations(u,2)));H=[frozenset(s) for n in range(3,7) for s in combinations(u,n)];W=P+H
 D2=[(i,j) for i,j in combinations(range(15),2) if not P[i]&P[j]];D3=[(i,j,l) for i,j,l in combinations(range(15),3) if len(P[i]|P[j]|P[l])==6];assert len(D2)==45 and len(D3)==15
 caps={}
 for s in W:
  d=prod(s&free);r,t=R[s];v=[r*d,r*d,t*d];x=J.get((p,tuple(sorted(s)),tuple(sorted(s&free))),(0,0,0))
  for i in range(3):v[i]-=x[i]
  assert all(x>=0 for x in v);caps[s]=v
 states=((np.arange(1<<15,dtype=np.int64)[None,:]>>np.arange(15,dtype=np.int64)[:,None])&1)
 ca=np.array([caps[s][0] for s in P])[:,None]+np.array([caps[s][2] for s in P])[:,None]*states
 cb=np.array([caps[s][1] for s in P])[:,None]+np.array([caps[s][2] for s in P])[:,None]*(1-states)
 T=sorted((U-free)&({7,13,19,23,29} if p==0 else {7,13,29}));table={tuple(r['loss']):r for r in record['rows']}
 for loss,row in table.items():
  G=[{q:(q*q-single[p,q][i] if q in free else q) for q in u} for i in (0,1)]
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
  # Independent full matching expansion and ordered block values; unlike the
  # primary recurrence, explicitly subtract each complementary pair interaction.
  marginal=[]
  for h in H:
   x=high[h];best=np.maximum(x[0],x[1]);
   if len(h)!=3:marginal.append(best);continue
   j=U-h
   if tuple(sorted(h))>tuple(sorted(j)):continue
   y=high[j];best=np.maximum(best,np.maximum(y[0],y[1]))
   a0,b0,c0=caps[h];a1,b1,c1=caps[j]
   both=np.maximum.reduce([x[i]+y[l]-(a0+i*c0)*(a1+l*c1)-(b0+(1-i)*c0)*(b1+(1-l)*c1) for i,l in product(range(2),repeat=2)])
   assert np.all(best<=both) and np.all(both-best<=best)
   marginal.extend([best,both-best])
  assert len(marginal)==42
  # Full sort is intentionally independent of the primary partition operation.
  cost=np.sort(np.stack(marginal),axis=0)[-k:].sum(axis=0)
  assert N==row['N'] and N-int((base+cost).max())==row['survive'],(p,u,loss)
 lower=Fraction(1)
 for b,c in ([(0,3)] if p==0 else [(1,4),(2,5)]):
  for ts in product(*(C[q,b,c] for q in T)):
   available=[r for r in table if any(all(o in opts[t[i]] for o,t in zip(r,ts)) for i in (0,1))]
   assert available
   lower=min(lower,max(Fraction(table[r]['survive'],table[r]['N']) for r in available))
 assert lower==Fraction(record['minimum'])
 print('VERIFIED',p,u,tuple(sorted(free)),lower,len(table),flush=True)
 return len(table)
if __name__=='__main__':
 from concurrent.futures import ProcessPoolExecutor
 import archive_next_census
 rows=json.load(open('archive-next-census.json'))+json.load(open('archive-next-hybrid-positive.json'))
 assert len(rows)==61 and len({(r['parity'],tuple(r['U']),tuple(r['free'])) for r in rows})==61
 with ProcessPoolExecutor(4) as ex:n=sum(ex.map(verify,rows))
 assert n==1677
 print('PASS: rows',n,'endpoints',n*32768,flush=True)
