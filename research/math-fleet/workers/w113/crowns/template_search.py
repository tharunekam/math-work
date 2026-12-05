"""Exact mixed-support search. I receives full weight; J receives a common fill."""
import json
def adjacent(x, y):
    if x > y:
        return adjacent(y, x)
    if y < 5:
        return (y + 5 - x) % 5 in (2, 3)
    if x < 5:
        return y - 5 in ((0, 3), (0, 3), (1, 4), (1, 4), (2, 5))[x]
    x, y = x - 5, y - 5
    return ((y < 6 and (y - x) % 6 in (1,5)) or
            (y == 6 and x in (0,2,4)) or (y == 7 and x in (1,3,5,6)))

ADJ = [[adjacent(x, y) for y in range(13)] for x in range(13)]

edges = [(i,j) for i in range(13) for j in range(i) if ADJ[i][j]]
sets = [tuple(j for j in range(13) if m >> j & 1) for m in range(8192)]
edge_count = [sum((m >> i) & (m >> j) & 1 for i,j in edges) for m in range(8192)]
candidates = []
independent = [i for i,k in enumerate(edge_count) if not k]
for i in independent:
    wings = sum(1 << z for z in range(13) if z not in sets[i] and not any(ADJ[z][v] for v in sets[i]))
    j = wings
    while j:
        if edge_count[j]:
            candidates.append((i,j,len(sets[j]),edge_count[j]))
        j = (j-1) & wings
candidates.sort(key=lambda c: (-len(sets[c[0]]),c[3]/c[2]**2))

def test(w):
    total=sum(w)
    mass=[sum(w[x] for x in S) for S in sets]
    if 2*sum(w[:5])>total or w[4]==0 or w[6]>w[5] or w[8]>w[5] or w[9]>w[8] or any(5*mass[i]>=2*total for i in independent):
        return None
    if 50*sum(w[i]*w[j] for i,j in edges) <= 4*total**2:
        return None
    mins = [min((w[x] for x in S),default=0) for S in sets]
    for i,j,k,e in candidates:
        d=total-2*mass[i]
        if 0<=d<=2*k*mins[j] and 25*e*d**2 <= 2*total**2*k**2:
            return i,j
    return False

if __name__ == '__main__':
    balanced=[8]*5+[5]*8
    uncovered=[4,14,8,4,11,12,9,7,10,4,5,8,6]
    assert test(balanced) is not False and test(balanced) is not None
    assert test(uncovered) is False
    assert max(sum(balanced[v] for v in sets[i]) for i in independent) == 31
    assert 2*sum(balanced[i]*balanced[j] for i,j in edges) == 2090
    assert 2*sum(balanced[i]*balanced[j] for i,j in edges if min(i,j)>=5) == 650
    print(json.dumps({'graph_edges':len(edges),'independent_sets':len(independent),
        'positive_edge_templates':len(candidates),'admissible_uncovered_weights':uncovered,
        'balanced':{'normalized_weights':'[8,8,8,8,8,5,5,5,5,5,5,5,5]/80',
                    'maximum_independent_weight':'31/80','ordered_energy':'209/640',
                    'exterior_only_ordered_energy':'13/128'}}, indent=2))
