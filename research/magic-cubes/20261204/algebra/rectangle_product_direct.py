"""Independent exact rational audit of the fixed 1729 rectangle at radius 3."""
from itertools import product
from collections import Counter
from rectangle_product import DATA,exact_pair,evaluate
coords=list(product(range(-3,4),repeat=2))
points=[[exact_pair(a,c) for c in coords if c!=(0,0) and c not in a[3]] for a in DATA]
out=Counter(evaluate(p,q) for p in points[0] for q in points[1])
print('direct signed-axis pairs',sum(out.values()),'exact positive results',dict(out))
assert sum(out.values())==2116 and out['witness']==0

