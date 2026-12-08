import csv
import json
from pathlib import Path
from math import comb

rows = list(csv.DictReader(Path(__file__).with_name('witnesses.csv').open()))
assert len(rows) == 49
assert len({(w['m'], w['c']) for w in rows}) == len(rows)
checks = 0
for w in rows:
    m,c,a,b,r = (int(w[k]) for k in ('m','c','a','b','r'))
    p = tuple(w['p'])
    assert len(p) == 5 and 2 <= r < a and b >= 2
    assert a*b + comb(r,2) + len(set(p)) == c > m
    # k ordinary A anchors, j distinguished A anchors. For fixed k,j the
    # palette is affine in y on each of the three right-count categories.
    for k in range(a-r+1):
        for j in range(r+1):
            x=k+j
            for lo,hi in [(0,0),(1,1),(2,b)]:
                roles = [0]
                if x: roles.append(1)
                if lo: roles.append(2)
                if x >= 2 and k: roles.append(3)
                if lo >= 2: roles.append(4)
                offset=comb(j,2)+len({p[i] for i in roles})
                checks+=1
                if x==0:
                    assert offset != m, w
                else:
                    y,rem=divmod(m-offset,x)
                    assert rem or not lo <= y <= hi, (w,k,j,y)
print(json.dumps({'witnesses':len(rows),'exact_category_checks':checks,'max_marked_clique':max(int(w['r']) for w in rows),'forbidden_occurrences':0},sort_keys=True))
