"""Ternary CP40 checker using exact six-anchor geometry and rank-resultant elimination.
The imported CP43 and CP54 source bytes are checked before execution.
"""
import hashlib,importlib.util,json,sys
from itertools import combinations,product
from math import prod
from pathlib import Path

import sympy as S

def module(name,path,digest):
 assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
 spec=importlib.util.spec_from_file_location(name,path)
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 return m
def anchor_check(row, groups, ranks, base):
 # Every pair in a diameter-tree component has an explicit trigonometric length.
 form_for={k:f for f,ks in groups.items() for k in ks}
 assigned={key:r for r,ks in zip(ranks,groups.values()) for key in ks}
 def key(i,j):return base.cyclic_pair(i,j)
 connected={i for i in range(13) if sum(key(i,j) in form_for for j in range(13) if i!=j)==5}
 if len(connected)!=6:return None
 sites=tuple(sorted(connected))
 assert all(key(i,j) in form_for for i,j in combinations(sites,2))
 forms=tuple(dict.fromkeys(form_for[key(i,j)] for i,j in combinations(sites,2)))
 if len(forms)<5:return None
 variables_used={idx for f in forms for h,c in f for idx,n in enumerate(h) if n}
 if len(variables_used)!=1:return None
 idx,=variables_used;u=V[idx]
 rank_for={f:r for f,r in zip(groups,ranks)};rs=tuple(rank_for[f] for f in forms)
 if not 5<=len(set(rs))<=8:return None
 forms=tuple(f for i,f in enumerate(forms) if rs.index(rs[i])==i)
 rs=tuple(dict.fromkeys(rs))
 def even_poly(p):
  pp=S.Poly(p,u,domain=S.ZZ);assert all(i%2==0 for (i,),c in pp.terms())
  return base.poly(sum(c*base.T**(i//2) for (i,),c in pp.terms()))
 fracs=[tuple(even_poly(g) for g in S.fraction(squared(f))) for f in forms]
 scale=base.ONE
 for n,d in fracs:scale=scale.lcm(d)
 assert scale.eval(0)>0 and scale.count_roots(0,S.Rational(9,25))==0
 lengths=[p*scale.exquo(d) for p,d in fracs]
 if idx:
  # Certify that any strict rank order forces u < 1/4 using sign-invariant
  # intervals above 1/4. Any zero of a difference violates strict rank order.
  order=sorted(range(len(forms)),key=lambda i:rs[i])
  diffs=[lengths[j]-lengths[i] for i,j in zip(order,order[1:])]
  lo,hi=S.Rational(1,16),S.Rational(9,25);F=prod(diffs).sqf_part()
  intervals=F.intervals(eps=S.Rational(1,1000000),inf=lo,sup=hi)
  points=[lo]+[(a+b)/2 for a,b in zip([lo]+[q[0][1] for q in intervals],[q[0][0] for q in intervals]+[hi]) if a<=b]+[hi]
  if any(all(p.eval(t)>0 for p in diffs) for t in points):return None
 base.ANCHORS=sites
 base.EXTERIOR_SITES=tuple(i for i in (0,10,11,12,6,4,5,1,2,3,7,8,9) if i not in sites)

 class FlexibleSix(base.SixAnchors):
     def patterns(self,site,ranks):
         known = dict(zip(ranks,self.lengths))
         missing = sorted(set(range(1,9))-known.keys())
         assert 0 <= len(missing) <= 3
         bounds = [self.bounds[base.cyclic_pair(i,site)] for i in base.ANCHORS]
         for pattern in product(*(range(lo,hi+1) for lo,hi in bounds)):
             labels = dict(zip(base.ANCHORS,pattern))
             equations = []
             for coeff,constant in self.relations:
                 # The CP43 checker accepts three unknown columns. When only
                 # two or one rank is missing, the unused columns remain zero.
                 entries = [base.ZERO]*3
                 for i,p in coeff.items():
                     label = labels[i]
                     if label in known:
                         constant += p*known[label]
                     else:
                         entries[missing.index(label)] += p
                 equations.append(tuple(entries+[constant]))
             yield pattern,tuple(equations)
 
 model=FlexibleSix.__new__(FlexibleSix)
 model.bounds={(i,j):tuple(map(int,row['ranks'][2*(6*i+j-1):2*(6*i+j)])) for i in range(13) for j in range(1,7)}
 for k,r in assigned.items():
  lo,hi=model.bounds[k];assert lo<=r<=hi
  model.bounds[k]=(r,r)
 model.known_group={k:rs.index(r) for k,r in assigned.items() if r in rs}
 model.lengths=lengths
 a,b,c=sites[:3]
 model.gbb,model.gcc,model.gbc=model.gram(b,b),model.gram(c,c),model.gram(b,c)
 model.basis=model.gbb*model.gcc-model.gbc**2
 model.relations=[model.anchor_relation(i) for i in sites[3:]]
 live,stages=model.enumerate(rs)
 signatures=[]
 for patterns,matrix,roots in live:
  if roots.is_zero:return None
  try:certificate=base.external_signatures(model,matrix,roots,rs)
  except AssertionError:return None
  signatures.append(certificate)
 base.determinant.cache_clear()
 return {'method':'six fixed planar anchors','anchors':sites,'anchor_angle_index':idx+1,'anchor_ranks':rs,'stages':stages,'extension_certificates':signatures}

def run(row,tern,base):
 groups,_,options=tern.get_groups(row);results=[]
 for ranks in product(*options):
  certificate=anchor_check(row,groups,ranks,base)
  if certificate is None:
   equations=[e.as_numer_denom()[0] for _,_,_,e in tern.eqs_for(ranks,groups)]
   certificate=tern.eliminate(equations)
  results.append({'ranks':ranks,'certificate':certificate})
 return {'marked':row['J'],'mask':row['mask'],'word':row['word'],
         'coordinate_pairs':sum(map(len,groups.values())),'distinct_forms':len(groups),
         'assignments':results,'all_excluded':all(e['certificate'] is not None for e in results)}

if __name__=='__main__':
 p=Path(sys.argv[1]);raw=p.read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='ea8248df64de72fdb5dd7601fcc32f0f1df6a45381d1e201f8ced6f1d7bad8b7'
 rows=[r for r in json.loads(raw) if r['arity']==3];n=int(sys.argv[2]);assert len(rows)==30 and 1<=n<=30
 base=module('six_anchor',Path(sys.argv[3]),'a7550a02cf6f7f329a2c6c0120f62688e0d3cd267ce8f6764fd9a367ebf19ebf')
 tern=module('three_angles',Path(sys.argv[4]),'c6954048d238da02a3e0ed50aa3aa5d7afdc7049a7898a58b7bf5a9dd67091ee')
 V=tern.V;squared=tern.squared
 print(json.dumps(run(rows[n-1],tern,base),indent=2))
