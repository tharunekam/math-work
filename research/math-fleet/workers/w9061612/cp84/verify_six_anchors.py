"""Check the first (3,4,6) unary word against six fixed planar sites."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations,product
import hashlib,importlib.util,json,sys
import sympy as S

def module(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def prove(n,line,coords,audit,base):
 J,M,w,s=line;assert len(set(w)-{'0'})==1
 d=coords.coordinate_lengths(J,M,w);gs=defaultdict(list)
 for k,f in d.items():gs[f].append(k)
 iv={(i,j):tuple(map(int,s[2*(6*i+j-1):2*(6*i+j)])) for i in range(13) for j in range(1,7)}
 ranges=[range(max(iv[k][0] for k in ks),min(iv[k][1] for k in ks)+1) for ks in gs.values()]
 sites=tuple(i for i in range(13) if sum(base.cyclic_pair(i,j) in d for j in range(13) if i!=j)==5)
 assert len(sites)==6 and all(base.cyclic_pair(i,j) in d for i,j in combinations(sites,2))
 base.ANCHORS=sites;base.EXTERIOR_SITES=tuple(i for i in (0,10,11,12,6,4,5,1,2,3,7,8,9) if i not in sites)
 maxpower=max(abs(a) for form in gs for (a,b),c in form)
 lengths=[]
 for form in gs:
  v=sum((c*audit.num(h,(maxpower,0)) for h,c in form),audit.Z);assert all(i%2==0 and j==0 for (i,j),c in v.terms())
  lengths.append(base.poly(sum(c*base.T**(i//2) for (i,j),c in v.terms())))
 out=[]
 for ranks in product(*ranges):
  if len(set(ranks))!=5:return None
  model=base.SixAnchors.__new__(base.SixAnchors);model.lengths=lengths
  model.known_group={k:i for i,ks in enumerate(gs.values()) for k in ks}
  model.bounds=dict(iv)
  for key,j in model.known_group.items():model.bounds[key]=(ranks[j],ranks[j])
  a,b,c=sites[:3];model.gbb,model.gcc,model.gbc=model.gram(b,b),model.gram(c,c),model.gram(b,c)
  model.basis=model.gbb*model.gcc-model.gbc**2;model.relations=[model.anchor_relation(i) for i in sites[3:]]
  live,stages=model.enumerate(ranks);survivors=[]
  for patterns,matrix,roots in live:
   try:extension=base.external_signatures(model,matrix,roots,ranks)
   except AssertionError:extension={'remaining_roots':str(roots.as_expr()),'patterns':patterns}
   survivors.append(extension)
  out.append({'ranks':ranks,'stages':stages,'remaining':survivors})
 return {'position':n,'marked':J,'mask':M,'word':w,'six_anchor_sites':sites,'assignments':out,'excluded':all(all(a.get('total_upper_bound',19)<18 for a in row['remaining']) for row in out)}

if __name__=='__main__':
 ra=Path(sys.argv[1]);n=int(sys.argv[2]);coords=module('coord',Path(sys.argv[3]));audit=module('audit',Path(sys.argv[4]));base=module('base',Path(sys.argv[5]))
 print(json.dumps(prove(n,coords.rows(ra)[n-1],coords,audit,base),indent=2))
