"""Verify the sharp 1/54 half bound on the 23 registered class-six polytopes."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, permutations
from math import lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
BOUND = Q(1, 54)
SOURCE = "049b67d8796924aeb3dfa8fea5ba750db53d2fe12172da163c0f3ac39d790208"
SLOT_ROWS = (30,225,1793,2337,1601,1546,2322,2818,204,180,2100,1224)

def read(path):
    data = path.read_bytes()
    return json.loads(data), sha256(data).hexdigest()

def one_half(w, order):
    left = Q(1, 2)
    answer = [Q(0)] * len(w)
    for i in order:
        answer[i] = min(w[i], left)
        left -= answer[i]
    assert left == 0 and sum(answer) == Q(1, 2)
    assert all(0 <= x <= y for x, y in zip(answer, w))
    return tuple(answer)

def verify_cell(cell, packet):
    assert packet["mask"] == cell["mask"]
    labels = cell["types"]
    n = len(labels)
    W = [tuple(map(Q, w)) for w in cell["vertices"]]
    assert all(len(w) == n and min(w) >= 0 and sum(w) == 1 for w in W)
    m = len(W)
    neighbors = [[j for j, y in enumerate(labels) if not x & y] for x in labels]
    orders = [tuple(x) for x in packet["orders"]]
    assert len(set(orders)) == len(orders)
    assert all(sorted(x) == list(range(n)) for x in orders)
    perms = [tuple(q[0]) for q in packet["simplices"]]
    assert sorted(perms) == list(permutations(range(m)))
    stats = dict(leaves=0, controls=0, positive_terms=0, midpoints=0, thirds=0)
    maximum = Q(0)

    @lru_cache(None)
    def half(w, order_id):
        x = one_half(w, orders[order_id])
        y = tuple(sum(x[j] for j in adj) for adj in neighbors)
        return x, y

    @lru_cache(None)
    def cross(v, w, order_id):
        x, _ = half(v, order_id)
        _, y = half(w, order_id)
        return sum(a*b for a,b in zip(x,y))/2

    def tree(vertices, node):
        nonlocal maximum
        if "edge" in node:
            i, j = node["edge"]
            assert 0 <= i < m and 0 <= j < m and i != j and len(node["children"]) == 2
            t = Q(node.get("right_weight", "1/2"))
            assert t in (Q(1,2), Q(2,3))
            stats["midpoints" if t == Q(1,2) else "thirds"] += 1
            mid = tuple((1-t)*a+t*b for a,b in zip(vertices[i],vertices[j]))
            for k, child in zip((i,j), node["children"]):
                new = list(vertices)
                new[k] = mid
                tree(new, child)
            return
        mixture = node["mixture"]
        assert mixture and all(type(z) is int and z > 0 and 0 <= i < len(orders) for z,i in mixture)
        den = sum(z for z,_ in mixture)
        stats["leaves"] += 1
        stats["positive_terms"] += len(mixture)
        for i in range(m):
            for j in range(i+1):
                value = sum(z*cross(vertices[i],vertices[j],u) for z,u in mixture)/den
                assert value <= BOUND, (cell["mask"], i, j, value)
                stats["controls"] += 1
                maximum = max(maximum, value)

    for perm, node in packet["simplices"]:
        verts = [tuple(sum(W[k][i] for k in perm[:r])/r for i in range(n)) for r in range(1,m+1)]
        tree(verts, node)
    return dict(mask=cell["mask"],corners=m,orders=len(orders),chambers=len(perms),max_control=str(maximum),**stats)

def exact_center(cell):
    labels, vertices = cell["types"], cell["vertices"]
    d = len(labels)
    weights = [sum(Q(w[i]) for w in vertices)/len(vertices) for i in range(d)]
    den = lcm(2,*(x.denominator for x in weights))
    capacities = [int(x*den) for x in weights]
    assert den == 18 and min(capacities) > 0 and sum(capacities) == den
    adj = [sum(1 << k for k,b in enumerate(labels) if not a & b) for a in labels]
    assert all(not a & (1<<i) for i,a in enumerate(adj))
    assert all(not a & b for i,a in enumerate(adj) for j,b in enumerate(adj) if a>>j&1)
    assert all((a>>j&1) or a & b for i,a in enumerate(adj) for j,b in enumerate(adj))
    assert set(SLOT_ROWS).issubset(labels)
    assert all(sum((adj[i] >> labels.index(s)) & 1 for s in SLOT_ROWS) == 4 for i in range(d))
    assert all(sum(capacities[j] for j in range(d) if a >> j & 1) == den//3 for a in adj)
    def coloring(num):
        colors = [-1]*d
        def find(left):
            if not left:
                return list(colors)
            def blocked(i):
                return {colors[j] for j in range(d) if colors[j] >= 0 and adj[i] >> j & 1}
            i = max(left,key=lambda k:(len(blocked(k)),(adj[k]&sum(1<<j for j in left)).bit_count()))
            banned = blocked(i)
            for col in range(min(num,max(colors)+2)):
                if col not in banned:
                    colors[i]=col
                    out=find(left-{i})
                    if out is not None:
                        return out
                    colors[i]=-1
            return None
        return find(set(range(d)))
    assert coloring(3) is None
    four = coloring(4)
    assert four and all(four[i] != four[j] for i in range(d) for j in range(d) if adj[i] >> j & 1)
    mass = [0]*(1<<d)
    cost = [0]*(1<<d)
    optimum = den*den
    count = 0
    attaining = None
    for s in range(1<<d):
        if s:
            bit=s&-s
            i=bit.bit_length()-1
            prev=s-bit
            mass[s]=mass[prev]+capacities[i]
            cost[s]=cost[prev]+capacities[i]*mass[prev&adj[i]]
        rest=den//2-mass[s]
        if rest < 0:
            continue
        if rest == 0:
            count += 1
            if cost[s] < optimum:
                optimum,attaining=cost[s],(s,None,0)
            continue
        for p,a in enumerate(capacities):
            if not(s>>p&1) and rest < a:
                value=cost[s]+rest*mass[s&adj[p]]
                count += 1
                if value<optimum:
                    optimum,attaining=value,(s,p,rest)
    assert optimum==6 and Q(optimum,den*den)==BOUND
    d3_failure=next(ss for ss in combinations_with_replacement(range(d),6)
                    if all(sum((a>>i)&1 for i in ss)<=2 for a in adj))
    return dict(mask=cell["mask"],capacities=capacities,order=den,degree=den//3,
                chromatic_number=4,four_coloring=four,triangle_free=True,maximal=True,
                class_six_landmark_masks=list(SLOT_ROWS),D3_failing_slots=list(d3_failure),
                endpoints_tested=count,minimum_edges=optimum,attaining=attaining,minimum=str(BOUND))

def main():
    source=Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"landmark-six-clipped.json"
    packet_path=Path(sys.argv[2]) if len(sys.argv)>2 else HERE/"class-six-sharp.json"
    cells,h=read(source)
    packet,ph=read(packet_path)
    assert h==SOURCE and packet["bound"]==str(BOUND)
    assert packet["source_commit"]=="fabfb55440c4f1adf3c26764ff403207f935221f"
    assert len(cells)==len(packet["cells"])==23
    checks=[verify_cell(c,v) for c,v in zip(cells,packet["cells"])]
    witnesses=[exact_center(c) for c in cells if len(c["vertices"])==3]
    assert [x["mask"] for x in witnesses]==[3,12,96,144]
    class_by_mask={c["mask"]:c for c in cells}
    first=class_by_mask[3]["types"]
    for witness in witnesses:
        labels=class_by_mask[witness["mask"]]["types"]
        iso=packet["center_isomorphisms"][str(witness["mask"])]
        assert sorted(iso)==list(range(len(first)))
        for i,j in enumerate(iso):
            assert witnesses[0]["capacities"][i]==witness["capacities"][j]
            assert all(bool(first[i]&first[k])==bool(labels[j]&labels[iso[k]]) for k in range(len(first)))
        witness["isomorphism_from_mask_3"]=iso
    print(json.dumps(dict(source_sha256=h,packet_sha256=ph,checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          sharp_cap=str(BOUND),cells=checks,witnesses=witnesses,
                          totals={k:sum(z[k] for z in checks) for k in ("orders","chambers","leaves","controls","positive_terms","midpoints","thirds")}),sort_keys=True,separators=(",",":")))

if __name__=="__main__":
    main()
