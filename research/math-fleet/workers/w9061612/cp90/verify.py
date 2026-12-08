"""Add exact six-site constraints to the W05 (3,4,6) rank verifier."""
from pathlib import Path
from collections import defaultdict
from itertools import product,combinations
from math import prod
import sympy as S
import hashlib,importlib.util,json,sys

def imp(name,path,h=None):
 if h:assert hashlib.sha256(path.read_bytes()).hexdigest()==h
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def candidate_quartets(groups,row,ranks,tern):
 fixed={k:r for r,ks in zip(ranks,groups.values()) for k in ks}
 rr=row['ranks'];iv={(a,b):tuple(map(int,rr[2*(6*a+b-1):2*(6*a+b)])) for a in range(13) for b in range(1,7)}
 fs=[S.factor(tern.squared(f)) for f in groups]
 denominator=S.lcm([v.as_numer_denom()[1] for v in fs])
 nums={r:S.Poly(S.cancel(denominator*v),x,y,domain=S.ZZ) for r,v in zip(ranks,fs)}
 candidates=[]
 for sites in combinations(range(13),4):
  ranges=[]
  for a,b in combinations(sites,2):
   key=tern.ck(a,b);lo,hi=iv[key]
   ranges.append((fixed[key],) if key in fixed else tuple(range(lo,hi+1)))
  if all(r in nums for j in ranges for r in j):candidates.append((prod(map(len,ranges)),sites,ranges))
 return nums,sorted(candidates)
def gram(pat,nums):
 a,b,c,d,e,f=[nums[r] for r in pat];A=a+b-d;B=a+c-e;C=b+c-f
 return 8*a*b*c+2*A*B*C-2*a*C*C-2*b*B*B-2*c*A*A
def signed_quartet(row,groups,ranks,sites,tern,B):
 nums,allq=candidate_quartets(groups,row,ranks,tern);choices=next((z for _,q,z in allq if q==sites),None)
 if choices is None:return None
 from functools import lru_cache
 import numpy as np
 T,R,U=B.BASIS;B.INTERVALS=((0,9,25),(0,1,1),(0,1,1))
 def convert(p):
  if p.is_zero:return B.sp.Poly(0,T,R,U,domain=S.ZZ)
  m=min(i+j for (i,j),v in p.terms());assert all((i+j-m)%2==0 for (i,j),v in p.terms())
  return S.Poly.from_dict({((i+j-m)//2,i,0):v for (i,j),v in p.terms()},B.BASIS,domain=S.ZZ)
 ranked=sorted(nums);conditions=[convert(nums[b]-nums[a]) for a,b in zip(ranked,ranked[1:])]
 conditions.append(S.Poly(1-16*T*R*R,T,R,U,domain=S.ZZ))
 conditions=[B.bernstein(f) for f in conditions]
 def certify(f):
  nodes=[]
  def walk(coeffs,conds,level,faces):
   if any(np.max(h)<=0 for h in conds):nodes.append('rank');return True
   if B.strictly_positive(coeffs,faces):nodes.append('+');return True
   if B.strictly_positive(-coeffs,faces):nodes.append('-');return True
   if level>=14:return False
   axis=level%2;nodes.append(axis);probes=[B.split(q,axis) for q in conds]
   for side,child in enumerate(B.split(coeffs,axis)):
    f=list(faces);lo,hi=f[axis];f[axis]=(lo,True) if side==0 else (True,hi)
    if not walk(child,[z[side] for z in probes],level+1,f):return False
   return True
  return nodes if walk(B.bernstein(convert(f)),conditions,0,B.ZERO_OPEN_BOUNDARIES) else None
 results=[]
 for pat in product(*choices):
  det=gram(pat,nums)
  if det.is_zero:return None
  exclusions=[]
  # Rank differences cannot vanish. All remaining factors must be nonzero
  # on the actual open angle box; every interior subdivision face is included.
  for f,k in det.factor_list()[1]:
   if any((nums[b]-nums[a]).rem(f).is_zero for a,b in combinations(nums,2)):exclusions.append({'rank_difference':True});continue
   if tern.box_nonzero(f.as_expr()):exclusions.append({'global_box':True});continue
   nodes=certify(f)
   if nodes is None:return None
   exclusions.append({'degrees':f.degree_list(),'nodes':nodes})
  results.append({'rank_choice':pat,'factor_checks':exclusions})
 return {'quartet':sites,'rank_choices':results}

def fiber_anchors(row,groups,ranks,tern,base):
 x,y=tern.x,tern.y
 target=S.Poly(3*x*x*y-2*x+y,*tern.V).monic()
 fs=[tern.factors(e.as_numer_denom()[0]) for _,_,_,e in tern.eqs_for(ranks,groups)]
 if not any(q and len(q)==1 and S.Poly(q[0],*tern.V).monic()==target for q in fs):return None
 yval=2*x/(1+3*x*x)
 def even(f):
  p=S.Poly(f,x,domain=S.QQ);assert all(i%2==0 for (i,),a in p.terms())
  return base.poly(sum(a*base.T**(i//2) for (i,),a in p.terms()))
 vals=[tuple(even(e) for e in S.fraction(S.factor(tern.squared(f).subs(y,yval)))) for f in groups]
 scale=base.ONE
 for a,b in vals:scale=scale.lcm(b)
 assert not base.has_root(base.interior_part(scale))
 lengths=[a*scale.exquo(b) for a,b in vals]
 allr=tuple(dict.fromkeys(ranks))
 if len(allr)<5:return None
 known=[lengths[ranks.index(r)] for r in allr]
 pairs={k:r for ks,r in zip(groups.values(),ranks) for k in ks}
 sites=tuple(i for i in range(13) if sum(base.cyclic_pair(i,j) in pairs for j in range(13) if i!=j)==5)
 if len(sites)!=6:return None
 base.ANCHORS=sites;base.EXTERIOR_SITES=tuple(i for i in (0,10,11,12,6,4,5,1,2,3,7,8,9) if i not in sites)
 class Model(base.SixAnchors):
  def patterns(self,site,rs):
   known=dict(zip(rs,self.lengths));missing=sorted(set(range(1,9))-known.keys())
   bounds=[self.bounds[base.cyclic_pair(i,site)] for i in sites]
   for pat in product(*(range(lo,hi+1) for lo,hi in bounds)):
    equations=[]
    for cs,const in self.relations:
     entries=[base.ZERO]*3
     for i,r in zip(sites,pat):
      p=cs.get(i,base.ZERO)
      if r in known:const+=p*known[r]
      else:entries[missing.index(r)]+=p
     equations.append(tuple(entries+[const]))
    yield pat,tuple(equations)
 model=Model.__new__(Model);model.lengths=known;model.known_group={k:allr.index(r) for k,r in pairs.items()}
 rr=row['ranks'];model.bounds={(a,b):tuple(map(int,rr[2*(6*a+b-1):2*(6*a+b)])) for a in range(13) for b in range(1,7)}
 for key,r in pairs.items():model.bounds[key]=(r,r)
 _,b,c=sites[:3];model.gbb,model.gcc,model.gbc=model.gram(b,b),model.gram(c,c),model.gram(b,c)
 model.basis=model.gbb*model.gcc-model.gbc**2
 try:model.relations=[model.anchor_relation(a) for a in sites[3:]]
 except AssertionError:return None
 live,stages=model.enumerate(allr);base.determinant.cache_clear()
 if live:return None
 return {'angle_curve':'y=2x/(1+3x²)','six_sites':sites,'stages':stages}

if __name__=='__main__':
 table,n,coord_path,audit_path,base_path,tern_path,flex_path,bern_path=sys.argv[1:]
 n=int(n);coords=imp('coords',Path(coord_path))
 inp=Path(audit_path).read_bytes();assert hashlib.sha1(b'blob '+str(len(inp)).encode()+b'\x00'+inp).hexdigest()=='c45d375119571d8437c64384377a27fd10604e4f'
 audit=imp('audit',Path(audit_path));audit.coordinate_lengths=coords.coordinate_lengths
 base=imp('base',Path(base_path),'a7550a02cf6f7f329a2c6c0120f62688e0d3cd267ce8f6764fd9a367ebf19ebf')
 tern=imp('tern',Path(tern_path),'c6954048d238da02a3e0ed50aa3aa5d7afdc7049a7898a58b7bf5a9dd67091ee')
 flex=imp('flex',Path(flex_path),'147f01bd7f890bba620839afc70746d5877c6c6b3d936d305a049af5359143d6');flex.squared=tern.squared;flex.V=tern.V
 x,y=tern.x,tern.y;bern=imp('bern',Path(bern_path))
 line=coords.rows(Path(table))[n-1];J,M,w,s=line;row={'J':J,'mask':M,'word':w,'ranks':s}
 groups=defaultdict(list)
 for key,form in coords.coordinate_lengths(J,M,w).items():groups[form].append(key)
 prior=coords.check(n,line,audit);extra=[];remaining=[]
 for ranks in prior['surviving_ranks']:
  cert=fiber_anchors(row,groups,ranks,tern,base)
  if cert is None:
   try:cert=flex.anchor_check(row,groups,ranks,base)
   except AssertionError:cert=None
  if cert is None:
   _,qu=candidate_quartets(groups,row,ranks,tern)
   target=[(0,6,7,11),(0,1,6,8)]+[sites for count,sites,z in qu if count<=4]
   for sites in dict.fromkeys(target):
    cert=signed_quartet(row,groups,ranks,sites,tern,bern)
    if cert is not None:break
  if cert is None:remaining.append(ranks)
  else:extra.append({'ranks':ranks,'certificate':cert})
 print(json.dumps({'position':n,'marked':J,'mask':M,'word':w,'prior_check':prior,'six_anchor_exclusions':[r for r in extra if 'quartet' not in r['certificate']],'quartet_exclusions':[r for r in extra if 'quartet' in r['certificate']],'surviving_ranks':remaining,'excluded':not remaining},indent=2))
