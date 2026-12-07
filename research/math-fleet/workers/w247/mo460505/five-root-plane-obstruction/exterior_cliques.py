"""Verify the Petersen matching obstruction and the two intrinsic STS(13) counts."""
from itertools import combinations
from collections import Counter

edges = list(combinations(range(5), 2))
petersen = set((i,j) for i,j in combinations(range(10),2)
               if set(edges[i]).isdisjoint(edges[j]))
def matchings(unused):
    if not unused:
        yield frozenset()
        return
    i = min(unused)
    for j in sorted(unused-{i}):
        edge = (min(i,j),max(i,j))
        if edge in petersen:
            for rest in matchings(unused-{i,j}):
                yield rest | {edge}
perfect = list(matchings(set(range(10))))
assert len(petersen) == 15 and len(perfect) == 6
assert all(len(a&b)==1 for a,b in combinations(perfect,2))

noncyclic = [[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[1,3,5],[3,7,9],[2,3,11],[3,6,8],[3,10,12],[2,4,6],[2,5,7],[2,8,10],[2,9,12],[1,6,9],[6,7,12],[6,10,11],[4,5,10],[1,7,10],[4,7,11],[4,8,9],[1,4,12],[1,8,11],[5,8,12],[5,9,11]]
cyclic = [[(d+k)%13 for k in base] for d in range(13) for base in ([0,1,4],[0,2,7])]
for label,rows,pasch_total,triangle_total in (("noncyclic",noncyclic,8,32),("cyclic",cyclic,13,52)):
    third = {frozenset((a,b)):next(iter(set(row)-{a,b})) for row in rows
             for a,b in combinations(row,2)}
    assert len(third)==78
    pasches = []
    for four in combinations(range(26),4):
        counts=Counter(x for i in four for x in rows[i])
        if len(counts)==6 and set(counts.values())=={2}:
            pasches.append(four)
    assert len(pasches)==pasch_total
    total=0
    for i,row in enumerate(rows):
        vertices=set(range(13))-set(row)
        adj={x:{y for y in vertices-{x} if third[frozenset((x,y))] in row} for x in vertices}
        tris=[(x,y,z) for x,y,z in combinations(sorted(vertices),3)
              if y in adj[x] and z in adj[x] and z in adj[y]]
        assert len(tris)==sum(i in h for h in pasches)
        assert all(len(adj[x]&adj[y])<=1 for x in vertices for y in adj[x])
        total+=len(tris)
    assert total==triangle_total
    print(label,len(pasches),total)
print("Petersen edge set",len(petersen),"perfect matchings",len(perfect),
      "pairwise intersection histogram",dict(Counter(len(a&b) for a,b in combinations(perfect,2))))
