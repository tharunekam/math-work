from importlib import util
from itertools import combinations
from pathlib import Path
import json,sys
spec=util.spec_from_file_location('geo','verify-core-pivots.py');g=util.module_from_spec(spec);spec.loader.exec_module(g)
d=Path(sys.argv[1]).read_text().splitlines();i,z=map(int,d[-1].split()[:2]);c,base,eligible=list(g.roots())[i]
f=[frozenset(map(int,l.split()[1:])) for l in d if l.startswith('B ')]
marks=set(c).union(*f);zcap=marks|{z}
nonshort=lambda a:set().union(*(g.other(u,v) for u,v in combinations(a,2)))
squares=base+f;ord_by=[nonshort(b) for b in squares]
collisions=[(u,v,w) for u,v in combinations(sorted(zcap),2) for w in g.other(u,v)&zcap if w>v]
assert not collisions,collisions
for j,(b,ordinary) in enumerate(zip(squares,ord_by)):
 assert len(ordinary)==9 and ordinary.isdisjoint(zcap)
 for k in range(j):
  old=squares[k]|ord_by[k]
  assert len(old&(ordinary|b))<=1,(k,j)
 for a in marks:
  assert g.other(z,a).isdisjoint(ordinary|b)
  for h in c[:5]:
   if a!=h and not(h in b and a in b):
    # A secant to h is on a compulsory nonpivot host through h.
    # An unfinished host at the same h may still coincide with the current one only
    # when its other positive mark already belongs to this physical quadrangle.
    assert g.other(h,a).isdisjoint(ordinary|b),(j,h,a)
print(json.dumps(dict(case=i,pivot=z,nonpivot_positives=len(marks),pivot_inclusive_cap_size=len(zcap),
 existing_double_hosts=len(base),extra_single_hosts=len(f),single_hosts=[sorted(b) for b in f])))
