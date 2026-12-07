"""Replay the closed one-third proof for landmark slot graph 6 using exact arithmetic."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from subprocess import run
import json
import tempfile

from landmark_degree_clips import build

home = Path(__file__).resolve().parent
def read(name):
    return json.loads((home / name).read_text())

def verify_bases(doc):
    labels = doc['labels']
    rows = doc['rows']
    assert rows == [30,225,1793,2337,1601,1546,2322,2818,204,180,2100,1224]
    assert all(not (row >> i & 1) and row.bit_count() == 4 for i, row in enumerate(rows))
    assert all((r >> j & 1) == (s >> i & 1) for i,r in enumerate(rows) for j,s in enumerate(rows))
    assert all(not (r & s) for i,r in enumerate(rows) for j,s in enumerate(rows) if r >> j & 1)
    supports = [m for m in range(4096) if m.bit_count()==4 and
                all(not(m & rows[i]) for i in range(12) if m >> i & 1)]
    assert labels == supports and set(rows) <= set(supports)
    assert all(a&b or a&c or b&c for a,b,c in combinations(labels,3))
    with tempfile.TemporaryDirectory() as folder:
        binary = str(Path(folder)/'bases')
        run(['g++','-std=c++17','-O2',str(home/'landmark_bases.cpp'),'-o',binary],check=True)
        out=run([binary],input=' '.join(map(str,[len(labels)]+labels)),text=True,capture_output=True,check=True)
    assert out.stderr.strip()=='bases 125970 nonsingular 43070 vertices 44'
    full=set(tuple(map(int,line.split())) for line in out.stdout.splitlines())
    assert len(doc['verts'])==44 and full==set(map(tuple,doc['verts']))

def verify_supports(doc, duals):
    labels,rows,verts = doc['labels'],doc['rows'],doc['verts']
    extras=[s for s in labels if s not in rows]
    counts=[0,0,0]
    used=set()
    for mask in range(256):
        if any(mask & b == mask for b in duals['maximal_masks']):
            counts[0]+=1
            continue
        cols=[j for j,s in enumerate(labels) if s in rows or mask >> extras.index(s) & 1]
        admissible=[v for v in verts if all(not a or j in cols for j,a in enumerate(v[1:]))]
        if not admissible or any(not any(v[j+1] for v in admissible) for j in cols):
            counts[1]+=1
            continue
        types=[labels[j] for j in cols]
        n=len(cols)
        y=[Q(0)]*(2*n)
        for j,z in duals['dual_exclusions'][str(mask)]:
            assert not y[j] and Q(z)>0
            y[j]=Q(z)
        assert sum(y[:n])==1
        for v in admissible:
            w=[Q(v[j+1],v[0]) for j in cols]
            slacks=[sum(t for t,b in zip(w,types) if not (a & b))-Q(1,3) for a in types]
            assert sum(a*b for a,b in zip(w+slacks,y))<=0
        used.add(str(mask))
        counts[2]+=1
    assert counts==[67,112,77] and used==set(duals['dual_exclusions'])

def one_half(w,order):
    n=len(w)
    assert sorted(order)==list(range(n))
    left=Q(1,2)
    part=[Q(0)]*n
    for i in order:
        part[i]=min(left,w[i])
        left-=part[i]
    assert left==0 and sum(part)==Q(1,2) and all(0<=v<=u for v,u in zip(part,w))
    return part

def inspect(tree,W,types,stats):
    if 'edge' in tree:
        a,b=tree['edge']
        assert a!=b and 0<=a<len(W) and 0<=b<len(W) and len(tree['children'])==2
        mid=[(x+y)/2 for x,y in zip(W[a],W[b])]
        for k,child in zip((a,b),tree['children']):
            new=list(W)
            new[k]=mid
            inspect(child,new,types,stats)
        return
    m=len(W)
    controls={(i,j):Q(0) for i in range(m) for j in range(i+1)}
    total=0
    for weight,order in tree['mixture']:
        assert isinstance(weight,int) and weight>0
        total+=weight
        halves=[one_half(w,order) for w in W]
        for (i,j) in controls:
            cross=sum(halves[i][a]*halves[j][b] for a in range(len(types)) for b in range(len(types)) if not types[a]&types[b])
            controls[i,j]+=weight*cross/2
    assert total
    cap=max(controls.values())/total
    assert cap<=Q(1,50)
    stats[0]+=1
    stats[1]+=len(controls)
    stats[2]+=len(tree['mixture'])
    stats[3]=max(stats[3],cap)

def example(doc):
    labels=doc['labels']
    indices=[0,1,2,3,4,6,7,8,9,11,12,14,15,16,17,19]
    types=[labels[j] for j in indices]
    w=[2,1,1,2,2,1,1,2,2,1,1,2,1,2,1,2]
    assert sum(w)==24
    adjacency=[[int(not a&b) for b in types] for a in types]
    degrees=[sum(x*y for x,y in zip(row,w)) for row in adjacency]
    assert min(degrees)==8
    assert all(sum(row[j] for j in range(16) if types[j] in doc['rows'])==4 for row in adjacency)
    assert all(max(sum(row[j] for j in seq) for row in adjacency)>=3 for seq in combinations_with_replacement(range(16),6))
    assert all(adjacency[i][j] or any(a and b for a,b in zip(adjacency[i],adjacency[j])) for i in range(16) for j in range(16))
    N=1<<16
    neighbor_masks=[sum(x<<j for j,x in enumerate(row)) for row in adjacency]
    mass=[0]*N
    cost=[0]*N
    independent=set()
    half_cost=10000
    for s in range(N):
        if s:
            low=s&-s
            j=low.bit_length()-1
            prev=s^low
            mass[s]=mass[prev]+w[j]
            cost[s]=cost[prev]+w[j]*mass[prev & neighbor_masks[j]]
        if cost[s]==0:
            independent.add(s)
        missing=12-mass[s]
        if missing==0:
            half_cost=min(half_cost,cost[s])
        elif missing==1:
            for j in range(16):
                if w[j]==2 and not(s>>j&1):
                    half_cost=min(half_cost,cost[s]+mass[s & neighbor_masks[j]])
    assert len(set(neighbor_masks))==16
    assert len(independent)==423 and max(mass[s] for s in independent)==8
    assert all(((N-1) ^ (s|t)) not in independent for s in independent for t in independent)
    assert set([30,1,63488,2016])<=independent and 30|1|63488|2016==N-1
    assert half_cost==9
    # In the full graph, a nine-slot obstruction would have a 3-regular graph on nine slots.
    return dict(vertices=sum(w),degree_sequence=sorted(d for d,u in zip(degrees,w) for _ in range(u)),six_multisets=54264,chromatic_number=4,independence_number=8,minimum_half_edges=half_cost)

def main():
    doc=read('landmark-six-rational.json')
    duals=read('landmark-six-support-duals.json')
    verify_bases(doc)
    verify_supports(doc,duals)
    cells=build(doc,duals)
    assert cells==read('landmark-six-clipped.json')
    trees=read('landmark-six-physical.json')
    assert len(cells)==23 and {str(c['mask']) for c in cells}==set(trees)
    stats=[0,0,0,Q(0)]
    for c in cells:
        W=[[Q(s) for s in w] for w in c['vertices']]
        for w in W:
            assert min(w)>=0 and sum(w)==1
            assert all(sum(v for v,t in zip(w,c['types']) if t >> j & 1)==Q(1,3) for j in range(12))
            assert all(sum(v for v,t in zip(w,c['types']) if not a&t)>=Q(1,3) for a in c['types'])
        inspect(trees[str(c['mask'])],W,c['types'],stats)
    print(json.dumps(dict(positive_supports=len(cells),leaves=stats[0],polar_controls=stats[1],
            physical_order_entries=stats[2],maximum_polar_upper=str(stats[3]),strict_example=example(doc)),sort_keys=True))

if __name__=='__main__':
    main()
