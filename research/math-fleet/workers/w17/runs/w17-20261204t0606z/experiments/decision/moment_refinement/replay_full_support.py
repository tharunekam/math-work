"""Exact standalone replay of a moment separation receipt.
Checks every rational model against structural rows, all strict RLT products,
and every previously inserted implication/tangent. Proposed cuts must be violated.
The general validity of a tangent is (v dot w-t)^2 >= 0.
"""
from fractions import Fraction as F
import json,math
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
V=range(16);ALL=65535
bits=lambda s:[i for i in V if s>>i&1]
INDS=[s for s in range(1,65536) if all(not(s&N[i]) for i in bits(s))]
MAXI=[s for s in INDS if all(s>>i&1 or s&N[i] for i in V)]
cycles=[c for c in range(65536) if c.bit_count()==5 and all((N[i]&c).bit_count()==2 for i in bits(c))]
ij=[(i,j) for i in V for j in range(i,16)]
forms=[([10 if i==j else 0 for j in V],0) for i in V]+[([-10 if i==j else 0 for j in V],2) for i in V]
forms += [([-10 if S>>i&1 else 0 for i in V],4) for S in MAXI]
forms += [([-10 if i<8 else 0 for i in V],5),([10*((27136>>i&1)-(38144>>i&1)) for i in V],0)]
def validate_model(model):
 vals=list(map(F,model));assert len(vals)==152
 D=math.lcm(*[x.denominator for x in vals]);nums=[int(x*D) for x in vals];w=nums[:16];M=[[0]*16 for _ in V]
 for (i,j),x in zip(ij,nums[16:]):M[i][j]=M[j][i]=x
 mass=lambda s:sum(w[i] for i in bits(s))
 prod=lambda s,t:sum(M[i][j] for i in bits(s) for j in bits(t))
 Q=lambda s:sum(M[i][j] for i in bits(s) for j in bits(s&N[i]))
 assert all(x>=0 for x in nums) and sum(w)==D and all(sum(M[i])==w[i] for i in V)
 assert all(5*w[i]<D for i in V) and all(5*mass(S)<2*D for S in MAXI)
 assert mass(255)*2<D and mass(38144)<mass(27136) and all(x>0 for x in w)
 assert all(w[i]+w[j]>0 for i,j in [(8,9),(11,12),(9,14),(12,15)])
 assert 25*Q(ALL)>4*D
 for i in V:
  assert all(5*prod(1<<i,S)<=2*w[i] for S in MAXI)
  assert 2*prod(1<<i,255)<=w[i] and prod(1<<i,38144)<=prod(1<<i,27136)
  assert all(5*M[i][j]<=w[i] for j in V)
 for S in INDS:
  nb=0
  for i in bits(S):nb|=N[i]
  T=ALL^(S|nb)
  if T:assert 100*prod(S,T)-10*mass(T)<4*D
 for c in cycles:
  bad=sum(1<<i for i in V if (N[i]&c).bit_count()<=1);tw=ALL^(c|bad)
  assert 5*(13*mass(bad)+6*mass(tw))>2*D
 rlt=0;strict=0
 for ia,(a,c) in enumerate(forms):
  ma=sum(a[i]*w[i] for i in V);v=[sum(a[i]*M[i][j] for i in V) for j in V]
  for ib,(b,d) in enumerate(forms[ia:],start=ia):
   z=c*d*D+c*sum(b[i]*w[i] for i in V)+d*ma+sum(v[i]*b[i] for i in V)
   assert z>0;strict+=1
   rlt+=1
 assert (rlt,strict)==(2080,2080)
 def mask(kind,I,j):
  assert kind in ('ordinary','paired') and type(I)is int and type(j)is int and 0<=I<=ALL and 0<=j<16 and not I>>j&1
  eligible=2*mass(I)<=D<=2*mass(I|(1<<j))
  def cost(S):return Q(S)+mass(S&N[j])-2*prod(S,S&N[j])
  en=cost(I) if kind=='ordinary' else cost(I)+cost(ALL^I^(1<<j))
  return eligible,25*en-(1 if kind=='ordinary' else 2)*D
 def shore(A,B):
  assert 0<=A<=ALL and 0<=B<=ALL and not A&B
  eligible=2*max(mass(A),mass(B))<=D
  z=max(Q(A)+Q(ALL^A),Q(B)+Q(ALL^B))
  return eligible,25*z-2*D
 def tangent(x):
  v=x['v'];assert len(v)==16 and all(type(a)is int for a in v)
  t=F(x['t']);p,q=t.numerator,t.denominator
  return q*q*sum(v[i]*v[j]*M[i][j] for i in V for j in V)-2*p*q*sum(v[i]*w[i] for i in V)+p*p*D
 return mask,shore,tangent
def replay(r):
 m,s,t=r['seed_counts'];masks=r['mask_cuts'][:m];shores=r['shore_cuts'][:s];tangents=r['psd_tangents'][:t];models=0
 for e in r['events']:
  if 'exact_model' not in e:continue
  mask,shore,tangent=validate_model(e['exact_model']);models+=1
  assert all(not mask(*x)[0] or mask(*x)[1]>0 for x in masks)
  assert all(not shore(*x)[0] or shore(*x)[1]>0 for x in shores)
  assert all(tangent(x)>=0 for x in tangents)
  o=e['oracle']
  for x in o['mask_cuts']:
   assert x not in masks and mask(*x)[0] and mask(*x)[1]<=0;masks.append(x)
  for x in o['shore_cuts']:
   x=sorted(x);assert x not in shores and shore(*x)[0] and shore(*x)[1]<=0;shores.append(x)
  for x in o['psd_cuts']:
   assert tangent(x)<0
   if x not in tangents:tangents.append(x)
 assert masks==r['mask_cuts'] and shores==r['shore_cuts'] and tangents==r['psd_tangents']
 return {'exact_models_replayed':models,'total_mask_implications':len(masks),'total_shore_implications':len(shores),'total_psd_tangents':len(tangents),'rlt_rows_per_model':2080,'strict_rlt_rows_per_model':2080,'all_cuts_valid_at_recorded_insertion':True,'solver_terminal':r['terminal'],'target_verified':False,'scope':'Full-support and strict-core/balance conditional domain. Checks exact model feasibility and cut separation; does not certify global infeasibility or its topological reduction.'}
if __name__=='__main__':
 import sys,gzip
 b=open(sys.argv[1],'rb').read();b=gzip.decompress(b) if sys.argv[1].endswith('.gz') else b
 print(json.dumps(replay(json.loads(b)),indent=2))
