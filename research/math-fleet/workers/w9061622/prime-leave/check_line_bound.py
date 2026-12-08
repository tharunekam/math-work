"""Check the prime-band obstruction and exhibit actual hosts at selected orders."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json


def is_prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def truncated_graph(order, degree, field):
    """W103's partial-fiber construction over the given odd prime field."""
    assert is_prime(field) and field % 2 and degree % 2 == 0
    assert (degree + 1) * field <= order <= field * field
    full, remainder = divmod(order, field)
    invpairs = [(a, pow(a, -1, field)) for a in range(1, field)
                if a < pow(a, -1, field)][:degree // 2]
    assert len(invpairs) == degree // 2
    selected = [a for pair in invpairs for a in pair]
    unused = [a for a in range(1, field) if a not in selected]
    classes = (selected + unused)[:full]
    assert len(classes) == full
    reflected = set()
    for a in range(field):
        b = (-1-a) % field
        if a < b and len(reflected) < 2*(remainder//2):
            reflected.update((a,b))
    if remainder % 2:
        reflected.add((field-1)//2)
    assert len(reflected) == remainder
    vertices = [(i,x) for i in classes for x in range(field)]
    vertices += [(0,s) for s in sorted(reflected)]
    number = {v:i for i,v in enumerate(vertices)}
    neighbors = [set() for _ in vertices]
    def edge(u,v,add=True):
        a,b = number[u], number[v]
        assert a != b
        if add:
            neighbors[a].add(b)
            neighbors[b].add(a)
        else:
            neighbors[a].remove(b)
            neighbors[b].remove(a)
    for i,j in combinations(range(full),2):
        if min(j-i,full+i-j) <= degree//2:
            a,b = classes[i],classes[j]
            for x in range(field):
                edge((a,x),(b,(a*b-x)%field))
    for s in reflected:
        for i in selected:
            edge((0,s),(i,(-s)%field))
        for i,j in invpairs:
            edge((i,(-s)%field),(j,(1+s)%field),False)
    return neighbors


def analyze(order,degree,field,offset):
    assert (degree+offset+1)**2 <= order < (degree+offset+3)**2 and is_prime(order)
    graph = truncated_graph(order,degree,field)
    assert len(graph) == order and all(len(row)==degree for row in graph)
    leave = [set() for _ in graph]
    common = Counter()
    for i,j in combinations(range(order),2):
        count=len(graph[i]&graph[j])
        common[count] += 1
        assert count<=1
        if count == 0:
            leave[i].add(j)
            leave[j].add(i)
    defect = order-1-degree*(degree-1)
    assert all(len(row)==defect for row in leave)
    bits=[sum(1<<j for j in row) for row in leave]
    triangles=Counter(sum((bits[i]&bits[j]).bit_count() for j in row)//2 for i,row in enumerate(leave))
    assert len(triangles)>1
    multiplier_bound=gcd(order-1,degree*(degree-1))
    assert multiplier_bound>2 and order>(multiplier_bound-1)**2*degree
    return dict(order=order,degree=degree,field=field,c=offset,leave_degree=defect,
                max_multiplier_group_order=multiplier_bound,
                codegree_histogram=dict(sorted(common.items())),
                leave_triangle_counts_by_vertex=dict(sorted(triangles.items())))


def check_plane(p,steps,alternates):
    """Test all line counts directly on a union of differences."""
    points={(x,y) for x in range(p) for y in range(p) if (x-y)%p in steps}
    masks={t:[sum(((t*y+c)%p,y) in points for y in range(p)) for c in range(p)]
           for t in alternates}
    for x in range(p):
        for y in range(p):
            lhs=sum(masks[t][(x-t*y)%p] for t in alternates)
            assert lhs==p*((x,y) in points)+(len(alternates)-1)*len(steps)


def main():
    check_plane(13,{1,2,11,12},{1,5,8,12})
    rows=[analyze(101,8,11,0),analyze(109,8,11,0),analyze(457,18,23,1)]
    print(json.dumps(rows,indent=2))


if __name__=='__main__':
    main()
