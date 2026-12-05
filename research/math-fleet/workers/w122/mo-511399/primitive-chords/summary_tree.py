from collections import Counter,defaultdict
from math import prod
from pathlib import Path
import json
from orbits import models

root=Path(__file__).parent
predicted=set();universe={};cohorts=Counter()
for k,abc in models(10**12,512):
    assert abc not in universe
    universe[abc]=k;cohorts['square_triangle' if k==0 else 'positive_descendant']+=1
    if 0<k<=4*65536 and k%4==0:predicted.add((abc,k//4))
seen=defaultdict(dict);extra=[];expected_found=set()
for line in (root/'tree-hits.tsv').open():
    k,a,b,c,x,y=map(int,line.split());abc=a,b,c
    assert universe[abc]==k and 1<=x<=65536 and y*y==prod(1+j*x for j in abc)
    assert x not in seen[abc];seen[abc][x]=y
    if (abc,x) in predicted:expected_found.add((abc,x))
    else:extra.append((k,abc,x,y))
assert predicted==expected_found
with (root/'tree-extras.jsonl').open('w') as out:
    for abc in sorted({r[1] for r in extra}):print(json.dumps([abc,sorted(seen[abc])],separators=(',',':')),file=out)
print(json.dumps(dict(curves=len(universe),cohorts=cohorts,limit=65536,integer_tests=len(universe)*65536,
    per_marked_model=Counter(map(len,seen.values())),origin_tangent_marks=len(predicted),other=extra),indent=2))
