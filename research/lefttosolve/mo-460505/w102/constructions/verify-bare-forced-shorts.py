"""A standard-library certificate that sample 1 is impossible before adding any host."""
from itertools import combinations, product
import json
from pathlib import Path

root = Path(__file__).parent
base = json.loads((root/'filtered-bose-base.json').read_text())
vectors = list(product(range(3),repeat=7))
encode = {v:i for i,v in enumerate(vectors)}
def add(a,b): return encode[tuple((x+y)%3 for x,y in zip(vectors[a],vectors[b]))]
def sub(a,b): return encode[tuple((x-y)%3 for x,y in zip(vectors[a],vectors[b]))]
def span(vs):
    B = {0}
    for v in vs:
        B = B|{add(x,v) for x in B}|{sub(x,v) for x in B}
    return B
def direct(triangle,limit):
    points = list(triangle)
    seen = set(triangle)
    steps = []
    for i,x in enumerate(points):
        for y in points[:i]:
            d = sub(x,y)
            if d not in defect: continue
            z = sub(defect[d],add(x,y))
            if z not in seen:
                steps.append([x,y,z])
                seen.add(z)
                points.append(z)
                if len(points)>=limit: return points,steps
    return points,steps

defect={1:0,2:0}
for raw in base['long_orbit_seeds']:
    triple=[encode[tuple(x)] for x in raw]
    t=add(add(triple[0],triple[1]),triple[2])
    for x,y in combinations(triple,2):
        for d in [sub(x,y),sub(y,x)]:
            assert defect.setdefault(d,t)==t

proofs=[]
for r,seed in [(852,[0,83,1421]),(1379,[0,480,887])]:
    P,steps=direct(seed,28)
    assert len(P)==6 and len(span(P))>27
    t=next(x for x in P if add(x,r) in P and sub(x,r) in P)
    proofs.append({'seed':seed,'joins':steps,'mandatory_points':P,
        'affine_span_order':len(span(P)),'ambient_triple':[sub(t,r),t,add(t,r)],
        'forced_native_direction':r})
for record in proofs:
    r=record['forced_native_direction']
    assert defect.setdefault(r,0)==0 and defect.setdefault(sub(0,r),0)==0

seed=[0,9,643]
P,steps=direct(seed,28)
assert len(P)==28 and len(steps)==25
print(json.dumps({'base':'filtered-bose-base.json','host_assignments_added':0,
    'native_direction_certificates':proofs,'final_seed':seed,'final_mandatory_joins':steps,
    'final_mandatory_points':P,'contradiction':'28 distinct points in one plane'},indent=2))
