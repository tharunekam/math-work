"""Independent 512-mask cap test for short diagonals of a 3 by 3 parallel grid."""
from collections import Counter
from itertools import combinations,product

def norm(p):
    return min(p,tuple(-x%3 for x in p))
def projective_line(a,b):
    return {a,b,norm(tuple((x+y)%3 for x,y in zip(a,b))),norm(tuple((x-y)%3 for x,y in zip(a,b)))}
uv=[(1,0),(0,1),(1,1)]
diagonals=[{norm(u+v),norm(u+tuple(-x%3 for x in v))} for u,v in product(uv,uv)]
assert len(set.union(*diagonals))==18
admissible=Counter()
max_sets=[]
for m in range(512):
    cells=[i for i in range(9) if (m>>i)&1]
    Q=set().union(*(diagonals[i] for i in cells))
    if any(len(projective_line(a,b)&Q)>2 for a,b in combinations(Q,2)):continue
    admissible[len(cells)]+=1
    max_sets.append(cells)
print(dict(sorted(admissible.items())))
maximum=max(admissible)
print('maximum',maximum,'example',next(L for L in max_sets if len(L)==maximum))
