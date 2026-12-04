from fractions import Fraction as F
import json
def add(p,q,f=F(1)):
 r=p.copy()
 for m,c in q.items():r[m]=r.get(m,F(0))+f*c
 return {m:c for m,c in r.items() if c}
def mul(p,q):
 r={}
 for m,c in p.items():
  for n,d in q.items():
   k=tuple(sorted(m+n));r[k]=r.get(k,F(0))+c*d
 return {m:c for m,c in r.items() if c}
def replay(d):
 N=d['neighbor_masks'];groups=d['groups'];I=d['mask'];j=d['pivot'];bits=lambda s:[i for i in range(16) if s>>i&1]
 assert len(groups)==4 and sum(groups)==I and all(not(x&y) for k,x in enumerate(groups) for y in groups[k+1:])
 A,B,C,D=groups
 assert not I>>j&1 and I&N[j]==C
 edges=[(u,v) for u in bits(I) for v in bits(I&N[u]) if u<v]
 expected={tuple(sorted((u,v))) for u in bits(A) for v in bits(B)}
 assert set(edges)==expected
 a,b,c,e=[{(i,):F(1)} for i in range(4)]
 q=add(mul(a,b),mul(c,add({():F(1,2)},add(add(a,b),add(c,e)),-1)))
 q={k:2*v for k,v in q.items()}
 aa,bb,cc,dd=list(map(F,d['thresholds']))
 assert 0<=cc and bb<=cc and F(1,2)<=aa+bb+2*cc+dd
 ds=[{(i,):F(1),():-x} for i,x in enumerate([aa,bb,cc,dd])]
 rhs={};rhs=add(rhs,mul(ds[2],ds[2]),2)
 rhs=add(rhs,ds[2],2*(aa+bb+2*cc+dd-F(1,2)))
 rhs=add(rhs,mul(c,ds[3]),2)
 rhs=add(rhs,mul({(2,):F(1),():-bb},ds[0]),2)
 rhs=add(rhs,mul({(2,):F(1),(0,):F(-1)},ds[1]),2)
 upper=2*aa*bb+2*cc*(F(1,2)-aa-bb-cc-dd)
 assert upper==F(d['cost_upper']) and add({():upper},q,-1)==rhs
 assert F(1,25)-upper==F(d['gap'])>0
 w=[F(x,d['example_denominator']) for x in d['example_numerators']]
 sums=[sum(w[i] for i in bits(g)) for g in groups]
 assert all(s>=t for s,t in zip(sums,[aa,bb,cc,dd])) and sums[0]<=sums[2]
 assert sum(sums)<=F(1,2)<=sum(sums)+w[j]
 cost=2*sums[0]*sums[1]+2*sums[2]*(F(1,2)-sum(sums))
 return {'verified':True,'mask':I,'pivot':j,'group_masses':list(map(str,sums)),
         'actual_example_cost':str(cost),'region_cost_upper':str(upper),'gap':d['gap'],
         'whole_region_polynomial_identity':True,'guard_count':7,'global_coverage':False}
if __name__=='__main__':
 import sys
 print(json.dumps(replay(json.load(open(sys.argv[1]))),indent=2))
