"""Verify a finite plane contradiction, using only ternary arithmetic and the supplied orbits."""
from itertools import combinations, product
import argparse, json
from pathlib import Path

root = Path(__file__).parent
cli = argparse.ArgumentParser()
cli.add_argument('--base', type=Path, default=root/'filtered-bose-base.json')
cli.add_argument('--hosts', type=Path, default=root/'strong-hosts.json')
cli.add_argument('--proof', type=Path, default=root/'strong-hosts-4-obstruction.json')
args = cli.parse_args()
base = json.loads(args.base.read_text())
hosts = json.loads(args.hosts.read_text())
proof = json.loads(args.proof.read_text())
V = list(product(range(3),repeat=7))
index = {v:i for i,v in enumerate(V)}
def add(a,b): return index[tuple((x+y)%3 for x,y in zip(V[a],V[b]))]
def sub(a,b): return index[tuple((x-y)%3 for x,y in zip(V[a],V[b]))]
def projective(a): return min(a,sub(0,a))
def line(a,b): return {projective(v) for v in (a,b,add(a,b),sub(a,b))}
def label(a): return index[tuple(a)]

D = {1:0,2:0}
def assign(directions, defect):
    for d in directions:
        for s in (d,sub(0,d)):
            assert D.setdefault(s,defect) == defect
for row in base['long_orbit_seeds']:
    t = list(map(label,row))
    assign([sub(x,y) for x,y in combinations(t,2)],add(add(t[0],t[1]),t[2]))
for record in hosts['hosts']:
    t = list(map(label,base['long_orbit_seeds'][record['orbit']]))
    h = projective(add(add(t[0],t[1]),t[2]))
    a,v = label(record['vertex_a']),label(record['vertex_v'])
    L = line(h,v)
    H = L|{a}|set().union(*(line(x,a) for x in L))
    L1,L2 = line(h,a),line(a,v)
    assign(L1-{a},sub(0,a) if record['signs'][0] else a)
    assign(L2-{v},sub(0,v) if record['signs'][1] else v)
    assign(H-(L|L1|L2),0)
def noncollinear(t):
    return any(sub(D[d],add(x,y)) != z for x,y,z in
        [t,t[1:]+t[:1],t[2:]+t[:2]] for d in [sub(x,y)] if d in D)
def closure(t):
    points=list(t)
    seen=set(t)
    for i,x in enumerate(points):
        for y in points[:i]:
            d=sub(x,y)
            if d in D:
                z=sub(D[d],add(x,y))
                if z not in seen:
                    seen.add(z)
                    points.append(z)
    return seen
seed=proof['seed']
assert len(set(seed))==3 and noncollinear(seed)
P=set(seed)
steps=[]
for row in proof['steps']:
    intersection,other=row[:3],row[3:]
    assert noncollinear(intersection) and set(intersection)<=P
    assert len(set(other))==3 and noncollinear(other)
    Q=closure(other)
    assert set(intersection)<=Q
    P|=Q
    steps.append(len(P))
assert len(P)==proof['mandatory_size'] and len(P)>27
print(json.dumps({'source':args.hosts.name,'triangle':seed,'plane_sizes_after_steps':steps,
    'forced_points':sorted(P),'contradiction':f'{len(P)} mandatory points on one 27-point plane'},indent=2))
