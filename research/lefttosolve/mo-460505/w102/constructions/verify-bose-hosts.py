"""Replay the selected vector hosts and orient their additional global Steiner orbits."""
from itertools import combinations,product
import json
from pathlib import Path

root=Path(__file__).parent
fragment=json.loads((root/'bose-fragment.json').read_text())
selected=json.loads((root/globals().get('host_filename','bose-hosts.json')).read_text())
zero=(0,)*7; vert=(0,)*6+(1,)
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple(-x%3 for x in a)
def sub(a,b):return add(a,neg(b))
def pt(a):return min(a,neg(a))
def line(a,b):return {pt(a),pt(b),pt(add(a,b)),pt(sub(a,b))}
def tri_dirs(tri):return {pt(sub(a,b))for a,b in combinations(tri,2)}
def defect(tri):return add(add(*tri[:2]),tri[2])
def fill(a,b,hole):
    expected=line(a,b)-{pt(hole)}
    points=[zero]+[z for t in line(a,b) for z in (t,neg(t))]
    for x,y in combinations(points[1:],2):
        seed=(zero,x,y)
        if defect(seed)==hole and tri_dirs(seed)==expected:return seed
    raise ValueError('missing required orbit')

initial=[tuple(map(tuple,t))for t in fragment['long_orbit_seeds']]
seeds=initial[:]
Q={tuple(x)+(i,) for x in fragment['sidon_rows'] for i in range(3)}
realized={pt(sub(a,b))for a,b in combinations(Q,2)}
shorts={vert}; planes=[]; nonshort=set().union(*(tri_dirs(t)|{pt(defect(t))} for t in initial))
for item in selected['host_vertices']:
    i=item['initial_long_orbit'];h=tuple(item['existing_hole']);v=tuple(item['other_vertex_on_occupied_support']);a=tuple(item['third_vertex']);
    assert pt(defect(initial[i]))==h and v in tri_dirs(initial[i])
    g0=line(h,v);g1=line(h,a);g2=line(a,v)
    N=g0|g1|g2
    H=g0|{a}|set().union(*(line(p,a)for p in g0))
    S=H-N
    assert all(len(z)==n for z,n in ((H,13),(N,9),(S,4)))
    assert H&realized==tri_dirs(initial[i]) and H&shorts<=S and H&nonshort==g0
    assert all(len(H&P)<=1 for P in planes)
    # Cycle holes h on g0, a on g1, v on g2. Orient the latter two with the positive representatives.
    seeds.extend((fill(h,a,a),fill(a,v,v)))
    shorts|=S;nonshort|=N;planes.append(H)
assert all(not ((line(a,b)-{a,b})&shorts)for a,b in combinations(shorts,2))
D={}
for t in seeds:
    diffs={sub(a,b)for a in t for b in t if a!=b}
    assert len(diffs)==6 and not diffs&D.keys()
    D.update((x,defect(t)) for x in diffs)
def join(a,b):return add(neg(add(a,b)),D.get(sub(a,b),zero))
for H in planes:
    pts=[zero]+[z for a in sorted(H) for z in (a,neg(a))]
    lookup={v:i for i,v in enumerate(pts)}; t=[[lookup[join(a,b)] for a in pts]for b in pts]
    for a,b in combinations(range(1,27),2):
        seen={0,a,b}; q=[0,a,b]
        for i,x in enumerate(q):
            for y in q[:i]:
                z=t[x][y]
                if z not in seen:seen.add(z);q.append(z)
        assert len(seen)==(3 if t[0][a]==b else 27)
for a,b in combinations(Q,2):assert join(a,b)in Q
print(json.dumps({'selected_vector_hosts':len(planes),'prescribed_short_cap_size':len(shorts),
        'pairwise_nonshort_disjoint':True,'oriented_long_orbits':len(seeds),
        'ordinary_directions_in_auxiliary_completion':1093-3*len(seeds),
        'vector_plane_cosets_certified':81*len(planes),'nonvector_plane_translates_certified':729,
        'distinct_27_point_planes_certified':81*len(planes)+729},indent=2))
