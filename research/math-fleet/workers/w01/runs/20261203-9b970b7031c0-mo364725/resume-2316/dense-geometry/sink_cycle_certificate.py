"""Local tetrahedron test at any forward-closed set S having no feasible unit root."""
from collections import Counter
from itertools import combinations, product
import json
from locked_tetra_certificate import FACES, colors


def run():
    counts = Counter()
    for pattern in colors():
        for signs in product((-1,1),repeat=sum(x != 0 for x in pattern)):
            it = iter(signs)
            edge = tuple(x*next(it) if x else 0 for x in pattern)
            faces = []
            for order,face in enumerate(FACES):
                entries = [(i,(-1)**j*edge[i]) for j,i in enumerate(face) if edge[i]]
                mult = Counter(abs(x) for i,x in entries)
                if len(entries) == 1 or len(mult) > 2 or (len(entries) == 2 and len(mult) > 1):
                    break
                if not entries:
                    faces.append(('Z',))
                    continue
                major = mult.most_common(1)[0][0]
                same = [(i,x) for i,x in entries if abs(x) == major]
                total = sum(x//major for i,x in same)
                nodes = [i for i,x in same]
                if len(entries) == 2:
                    faces.append(('O',nodes,total))
                else:
                    other = [x for i,x in entries if abs(x) != major]
                    source = abs(other[0]) if other else major
                    faces.append(('T',source,major,nodes,total,(-1)**order))
            else:
                for bit in range(1,1<<max(pattern)):
                    counts['tested_marked_admissible_labelings'] += 1
                    marked = {i+1 for i in range(max(pattern)) if bit & (1<<i)}
                    parents = list(range(6))
                    def root(x):
                        while parents[x] != x:
                            x = parents[x]
                        return x
                    ordinary,arcs,mono = [],Counter(),Counter()
                    for f in faces:
                        if f[0] == 'O':
                            _,nodes,total = f
                            ordinary.append((nodes[0],nodes[1],bool(total)))
                        if f[0] != 'T':
                            continue
                        _,i,j,nodes,total,osign = f
                        if i not in marked:
                            continue
                        if j not in marked or abs(total) != len(nodes):
                            break
                        for n in nodes[1:]:
                            parents[root(nodes[0])] = root(n)
                        arcs[(i,j)] += 1
                        if i == j:
                            mono[i] += osign*total//3
                    else:
                        if any(b and root(x)==root(y) for x,y,b in ordinary):
                            continue
                        if any((b or c) and root(x)!=root(y)
                               and {root(x),root(y)}=={root(u),root(v)}
                               for (x,y,b),(u,v,c) in combinations(ordinary,2)):
                            continue
                        counts['passing_sink_and_cluster_conditions'] += 1
                        assert all(x % 2 == 0 for x in arcs.values())
                        assert all(x == 0 for x in mono.values())
    return dict(counts=dict(counts), every_ordered_internal_arc_count_even=True,
                every_internal_monochromatic_signed_type_sum_zero=True)


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
