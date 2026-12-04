"""Independent exact replay of a quantitative Vega sparse-half cell.
Uses only Fraction arithmetic and polynomial identities; no numerical optimizer.
The dual factors are visibly nonnegative on the specified coordinate box.
"""
from fractions import Fraction as F
import json
def add(p,q,scale=F(1)):
 r=p.copy()
 for mon,c in q.items():r[mon]=r.get(mon,F(0))+scale*c
 return {m:c for m,c in r.items() if c}
def mul(p,q):
 r={}
 for a,b in p.items():
  for c,d in q.items():
   mon=tuple(sorted(a+c));r[mon]=r.get(mon,F(0))+b*d
 return {m:c for m,c in r.items() if c}
def replay(d):
 N=d['neighbor_masks'];V=range(16);I=d['mask'];j=d['pivot'];bits=lambda s:[i for i in V if s>>i&1]
 assert len(N)==16 and not(I>>j&1)
 c=[F(n,d['center_denominator']) for n in d['center_numerators']];r=F(d['radius'])
 l=[x-r for x in c];u=[x+r for x in c];assert all(0<=x<=y for x,y in zip(l,u))
 low=lambda i:{(i,):F(1),():-l[i]}
 high=lambda i:{():u[i],(i,):F(-1)}
 qi={}
 for i in bits(I):
  for k in bits(I&N[i]):
   mon=tuple(sorted((i,k)));qi[mon]=qi.get(mon,F(0))+1
 residual={():F(1,2),**{(i,):F(-1) for i in bits(I)}}
 neighbor_mass={(i,):F(1) for i in bits(I&N[j])}
 cost=add(qi,mul(residual,neighbor_mass),F(2));rhs={}
 for t in d['terms']:
  f=F(t['coefficient']);assert f>=0
  if t['kind']=='lower':p=low(t['i'])
  elif t['kind']=='lower_product':p=mul(low(t['i']),low(t['j']))
  elif t['kind']=='upper_lower_product':p=mul(high(t['i']),low(t['j']))
  else:raise ValueError(t['kind'])
  rhs=add(rhs,p,f)
 bound=F(d['cost_upper'])
 assert rhs==add({():bound},cost,-1)
 assert sum(u[i] for i in bits(I))<=F(1,2)<=sum(l[i] for i in bits(I|(1<<j)))
 gap=F(1,25)-bound;assert gap==F(d['gap']) and gap>0
 return {'verified':True,'radius':str(r),'ordinary_mask':I,'pivot':j,
         'upper_mass_I':str(sum(u[i] for i in bits(I))),
         'lower_mass_I_plus_pivot':str(sum(l[i] for i in bits(I|(1<<j)))),
         'exact_cost_upper':str(bound),'strict_gap':str(gap),'nonnegative_dual_terms':len(d['terms']),
         'uses_collar_or_strict_perturbation':False,'global_coverage':False}
if __name__=='__main__':
 import sys
 print(json.dumps(replay(json.load(open(sys.argv[1]))),indent=2))
