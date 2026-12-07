"""Reconstruct actual five-dimensional quotient directions and line availability at every internal pivot."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import numpy as np,json,sys
from itertools import combinations
u=SourceFileLoader('r','rank-six-heavy-graphs.py').load_module()
g=SourceFileLoader('c','check-seven-cores.py').load_module()
def run(r,z,B):
 C=r['core'];O=g.check(C,B);assert O
 # The ambient point lists lie in a linear copy of F3^6.
 image=np.array([min(g.ray[x],g.ray[g.add(x,z)],g.ray[g.add(x,g.op[z])]) for x in range(729)])
 R=sorted(set(image)-{0});assert len(R)==121
 occ=set(image[list(O)]);pos=set(image[C]);assert len(pos)==len(C) and not pos&occ
 # Every pivot plane whose image is contained in K/<z> occupies four K quotient rays.
 # The other pivot planes each occupy one. The observed ordinary rays occupy none.
 safe=set(R)-occ
 lin=set()
 for a,b in combinations(safe,2):
  c,d=image[g.add(a,b)],image[g.add(a,g.op[b])]
  if c in safe and d in safe:lin.add(tuple(sorted((a,b,c,d))))
 loc=sorted([list(map(int,x)) for x in lin])
 return dict(mask=r['mask'],layout=r['layout'],kernel=r['kernel'],pivot=z,mandatory_ordinary_quotient=len(occ),available_quotient=len(safe),known_distinct_positive_quotient=len(pos),eligible_contained_pivot_lines=loc,max_contained=(len(safe)-37)//3)
k=sys.argv[1];data=u.unpack(k+'-six-flat-census.json');L=json.load(open('templates-282.json'));res=[run(r,z,L[r['layout']]['blocks']) for r in data for z in r['inside_pivots']]
Path(k+'-internal-pivots.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
print([(r['pivot'],r['mandatory_ordinary_quotient'],r['available_quotient'],r['max_contained'],len(r['eligible_contained_pivot_lines'])) for r in res])
