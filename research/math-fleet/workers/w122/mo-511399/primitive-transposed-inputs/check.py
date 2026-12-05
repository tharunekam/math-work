import json
from collections import Counter
from math import gcd, prod
from pathlib import Path

folder=Path(__file__).resolve().parent
seeds={tuple(a):set(xs) for a,xs in map(json.loads,(folder/'candidates.jsonl').open())}
seen=set()
extra=[]
histogram=Counter()
for row in map(json.loads,(folder/'projected.jsonl').open()):
    model=tuple(row['abc'])
    assert model not in seen and gcd(*model)==1
    seen.add(model)
    assert row['status']=='completed' and int(row['bound'])==10**200
    marks=dict(row['marks'])
    assert seeds[model]<=marks.keys() and len(marks)==len(row['marks'])
    histogram[len(marks)]+=1
    for x,y in marks.items():
        assert 0<x<=10**200 and y>0 and y*y==prod(1+s*x for s in model)
        if x not in seeds[model]: extra.append((x,model,y))
assert seen==seeds.keys()
print(json.dumps(dict(all_verified=len(seen),positive_input_counts=histogram,extra=sorted(extra)),indent=2))
