"""Replay the rational tetrahedral certificate on the original 16-site active C6 host."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import json

EDGES = [[0,1],[2,3],[0,4],[2,4],[0,5],[3,5],[1,6],[2,6],[1,7],[3,7],[8,12],[8,13],[9,11],[9,13],[10,11],[10,12],[0,12],[0,13],[1,9],[1,10],[2,9],[2,12],[3,10],[3,13],[4,8],[4,11],[5,8],[5,11],[6,8],[6,11],[7,8],[7,11],[4,14],[4,15],[5,14],[5,15],[6,14],[6,15],[7,14],[7,15],[9,14],[12,14],[10,15],[13,15]]
SITES = range(16)
SIMPLEX = range(4)


def weights(u, v, c, d, m):
    """All inputs and outputs are scaled by 6, so total capacity is 6."""
    T = 1-(c+d)/2
    a, b = u-c, v-d
    P, Q = T-a, T-b
    return (P,Q,Q,P,T-u+d-m,c-d+m,m,Q-m,a,u,v,b,u,v,c,d)


def root_domains():
    # Coordinate planes in the statement use u+v<=14/25. These vertices
    # are independent of any of the midpoint or policy data in the packet.
    h = F(14,25)
    base = ((F(0),F(0)), (h,F(0)), (h/2,h/2))
    equal = ((F(0),F(0)), (h/2,F(0)), (h/2,h/2))
    zero = F(0)
    domains = []

    def tetra(name, pts):
        points = [tuple(F(v) for v in point) for point in pts]
        domains.append((name+'-'+str(len(domains)), tuple(weights(*v) for v in points)))

    def prism(name, low, high):
        # The standard staircase triangulation; coincident bottom/top
        # vertices produce lower-dimensional simplices already covered.
        for j in range(3):
            corners = low[:j+1] + high[j:]
            if len(set(corners)) == 4:
                tetra(name, corners)

    tetra('A1', [(0,0,0,0,0),(h/2,h/2,0,0,0),
                 (h/2,h/2,h/2,0,0),(h/2,h/2,h/2,h/2,0)])
    prism('A2', [(u,v,zero,zero,zero) for u,v in base],
                [(u,v,u,zero,zero) for u,v in base])
    prism('B1', [(e,e,c,c,zero) for e,c in equal],
                [(e,e,c,c,1-e) for e,c in equal])
    prism('B2', [(u,v,u-v,zero,zero) for u,v in base],
                [(u,v,u-v,zero,1-(3*u-v)/2) for u,v in base])
    return domains


def mixed(s,t):
    return sum(s[i]*t[j] + s[j]*t[i] for i,j in EDGES)/2


def main(path):
    raw=Path(path).read_bytes()
    packet=json.loads(raw)
    assert packet['schema']==1 and packet['scale']==6 and packet['raw_cost_bound']==[7,10]
    roots=root_domains()
    assert packet['regions']==[name for name,_ in roots]
    assert len(EDGES)==44 and len(set(tuple(sorted(e)) for e in EDGES))==44
    neighbors=[set() for _ in SITES]
    for i,j in EDGES:
        neighbors[i].add(j)
        neighbors[j].add(i)
    assert all(not (neighbors[i]&neighbors[j]) for i,j in EDGES)
    splits={(name,p):(i,j) for name,p,i,j in packet['splits']}
    leaves={(name,p):vals for name,p,vals in packet['leaves']}
    assert len(splits)==len(packet['splits']) and len(leaves)==len(packet['leaves'])
    assert not (splits.keys() & leaves.keys())
    max_cost=F(0)
    maximum_self=F(0)
    by_domain={}
    midpoints=0
    controls=0
    vertices=set()
    max_depth=0
    stream=sha256()

    def visit(name, path, corners):
        nonlocal max_cost,maximum_self,midpoints,controls,max_depth
        node=name,path
        if node in splits:
            i,j=splits.pop(node)
            assert i!=j and i in SIMPLEX and j in SIMPLEX
            mid=tuple((a+b)/2 for a,b in zip(corners[i],corners[j]))
            left,right=list(corners),list(corners)
            left[i]=mid
            right[j]=mid
            midpoints+=1
            visit(name,path+'0',left)
            visit(name,path+'1',right)
            return
        record=leaves.pop(node)
        assert len(record)==4
        selected=[]
        for cap,(den,data) in zip(corners,record):
            assert type(den) is int and den>0 and len(data)==len(SITES)
            assert all(type(x) is int for x in data)
            s=tuple(F(x,den) for x in data)
            assert sum(s)==3 and sum(cap)==6
            assert all(0<=v<=w for v,w in zip(s,cap))
            vertices.add(tuple(cap))
            selected.append(s)
        for i,j in combinations_with_replacement(SIMPLEX,2):
            value=mixed(selected[i],selected[j])
            assert value<=F(7,10), (node,i,j,value)
            max_cost=max(max_cost,value)
            if i==j:
                maximum_self=max(maximum_self,value)
            stream.update((str((name,path,i,j,value.numerator,value.denominator))+'\n').encode())
            controls+=1
        max_depth=max(max_depth,len(path))
        by_domain[name]=by_domain.get(name,0)+1

    for name,corners in roots:
        visit(name,'',corners)
    assert not leaves and not splits
    assert sum(by_domain.values())==149 and midpoints==140 and controls==1490
    return dict(sha256=sha256(raw).hexdigest(), domains=len(roots), splits=midpoints,
                interpolation_simplices=sum(by_domain.values()), leaves_by_domain=by_domain,
                distinct_weight_vectors=len(vertices), max_depth=max_depth, controls=controls,
                max_polarized_original_cost=str(max_cost/36), max_corner_cost=str(maximum_self/36),
                signed_controls_sha256=stream.hexdigest())


if __name__=='__main__':
    import sys
    path = sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('c6-active-simplex-policies.json')
    print(json.dumps(main(path),indent=2))
