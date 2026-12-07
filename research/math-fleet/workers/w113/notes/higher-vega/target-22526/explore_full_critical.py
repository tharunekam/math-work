"""Search and exactly certify the tied-neighbourhood necessary conditions for critical independence."""
import argparse
import itertools
import json
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import lcm
from pathlib import Path

ORIGINAL='4ab15c28b16aca4b5c4ae9c2e2a483360522abaea0a9114ec0dbd32df187df52'
BASE=Path(__file__).resolve().parent
def bits(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m^=b
def read(original):
 raw=Path(original).read_bytes();assert sha256(raw).hexdigest()==ORIGINAL
 return json.loads(raw)['source_rows']
def independent_set(rows,domain):
 return {m for m in range(domain+1) if m&domain==m and all(not(rows[x]&m)for x in bits(m))}
def maximal(inds):
 universe=0
 for m in inds:universe|=m
 return sorted(m for m in inds if all((m|1<<x)not in inds for x in bits(universe^m)))
def cells(rows,S,I):
 costs={x:rows[x]&I for x in bits(S^I)}
 patterns=sorted({min(p,I^p)for p in costs.values()if min(p.bit_count(),(p^I).bit_count())>=2})
 for sig in itertools.product((-1,0,1),repeat=len(patterns)):
  if 0 not in sig:continue
  g=dict(zip(patterns,sig));g.update({I^p:-s for p,s in zip(patterns,sig)})
  for p in costs.values():
   if min(p.bit_count(),(I^p).bit_count())<=1:g[p]=-1 if p.bit_count()<=1 else 1
  # Since every occupied owner site has positive weight, strict subsets have strictly smaller prices.
  if any(p!=q and p&q==p and a>=b and (a,b)!=(-1,-1) and (a,b)!=(1,1)for p,a in g.items()for q,b in g.items()):continue
  low=sum(1<<v for v,p in costs.items()if g[p]<0);tie=sum(1<<v for v,p in costs.items()if g[p]==0)
  if tie:yield sig,patterns,low,tie
def constraints(G,S,I,inds,maxima,patterns,sig,low,tie):
 # Records (mask, coefficient of its weight, right-hand coefficient of total/10, strict).
 L=[(0,0,0,False)]
 for x in bits(S):L.extend([(1<<x,-1,0,True),(1<<x,1,2,True)])
 for J in maxima:L.append((J,1,4,False))
 L.append((I,-1,-4,False))
 for p,s in zip(patterns,sig):
  if s:L.append((p,-s,-2*s,True))
  else:L.extend([(p,-1,-2,False),(p,1,2,False)])
 L.extend((G[x]&I,-1,-1,True) for x in bits(S^I))
 cand={m for m in inds if m&~(low|tie)==0}
 L.extend((m,1,1,True) for m in sorted(cand)if m&low and all(m|1<<j not in cand for j in bits((tie|low)^m)))
 return L
def solve(L,S):
 import numpy as np
 from scipy.optimize import linprog
 ids=list(bits(S)); a=np.array([[10*mul*int(bool(m&1<<j))-r for j in ids]+[int(strict)]for m,mul,r,strict in L])
 z=linprog([0]*len(ids)+[-1],A_ub=a,b_ub=[0]*len(a),A_eq=[[1]*len(ids)+[0]],b_eq=[1],bounds=[(0,None)]*(len(ids)+1),method='highs')
 if not z.success or z.x[-1]<1e-8:return None
 fr=[Fraction(float(y)).limit_denominator(10**6)for y in z.x[:-1]];den=lcm(*(v.denominator for v in fr));w={j:int(v*den)for j,v in zip(ids,fr)}
 assert sum(w.values())==den
 for m,mul,r,strict in L:
  val=10*mul*sum(t for j,t in w.items()if m>>j&1)-r*den
  assert val<0 if strict else val<=0
 return [w.get(j,0)for j in range(16)]
def main(args):
 G=read(args.original);S=args.domain;inds=independent_set(G,S);mx=maximal(inds);ans={}
 for I in mx:
  if args.owner and I!=args.owner:continue
  # Avoid reflection duplicates only in mathematical reporting, not computation.
  ct=0;reason=0;witness=None
  for sig,p,lo,tie in cells(G,S,I):
   L=constraints(G,S,I,inds,mx,p,sig,lo,tie)
   ct+=1
   w=solve(L,S)
   if w is None:continue
   for x in bits(I):
    patch=G[x]&tie
    if not patch:continue
    full=solve(L+[(patch,-1,-1,False)],S)
    if full is not None:
     witness={'owner':I,'sig':sig,'patterns':p,'lo':lo,'tie':tie,'x':x,'weights':full};break
   if witness:break
   reason+=1
  ans[str(I)]={'tested':ct,'nonstar_feasible':reason,'witness':witness}
  print(I,ct,'WITNESS'if witness else 'eliminated',flush=True)
  args.out.write_text(json.dumps(ans,indent=2))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--original',default=BASE.parent/'vega16-support-certificates.json');p.add_argument('--domain',type=int,default=65535);p.add_argument('--owner',type=int);p.add_argument('--out',type=Path,default=BASE/'full-critical-pilot.json');main(p.parse_args())
