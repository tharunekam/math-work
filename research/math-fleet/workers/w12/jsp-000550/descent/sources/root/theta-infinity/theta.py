"""The 16 halves of the infinity difference: all cyclic subgroups, the full action, and all ramified places."""
import ast,itertools,json
from pathlib import Path
p=Path(__file__).resolve().parent
univ=frozenset(range(6));char=[frozenset([s,univ-s])for i in [1,3] for tup in itertools.combinations(univ,i)for s in [frozenset(tup)]]
char=list(set(char));assert len(char)==16
perm=list(itertools.permutations(range(6)))
def fixes(s,m):return frozenset(m[i]for i in next(iter(s))) in s
ct=[sum(fixes(v,m)for v in char)for m in perm]
assert min(ct)>0 and not any(all(fixes(v,m)for m in perm)for v in char)
loc={};nums=0
for ln in (p/'places.txt').read_text().splitlines():
 if ln.startswith('THETA '):
  l,fields=ast.literal_eval(ln[6:]);assert [sum(e*f for e,f in L)for L in fields]==[6,10];loc[l]=sum((e,f)==(1,1) for L in fields for e,f in L)
assert loc=={2:0,3:8,5:1,509:0}
print(json.dumps(dict(geometric_halves=16,permutations=720,distribution_of_fixed_halves={j:ct.count(j)for j in sorted(set(ct))},globally_fixed_halves=0,fixed_halves_at_bad_finite_places=loc,real_fixed_halves=4,finite_places_with_no_half=[2,509],original_solved=False),indent=2))
