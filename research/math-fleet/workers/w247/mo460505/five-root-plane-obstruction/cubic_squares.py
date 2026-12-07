"""Count triangles and four-cycles on the ten points off each line of STS(13)."""
from itertools import combinations
from collections import Counter

noncyclic = [[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[1,3,5],[3,7,9],[2,3,11],[3,6,8],[3,10,12],[2,4,6],[2,5,7],[2,8,10],[2,9,12],[1,6,9],[6,7,12],[6,10,11],[4,5,10],[1,7,10],[4,7,11],[4,8,9],[1,4,12],[1,8,11],[5,8,12],[5,9,11]]
cyclic = [[(t+x)%13 for x in base] for t in range(13) for base in ([0,1,4],[0,2,7])]
def cubic_spectra(rows):
    pairs = {}
    for line in rows:
        for a,b in combinations(line, 2):
            key = frozenset((a,b))
            assert key not in pairs
            pairs[key], = set(line)-key
    assert len(pairs) == 78
    hist = Counter()
    for line in rows:
        points = set(range(13))-set(line)
        neighbors = {a:{b for b in points-{a} if pairs[frozenset((a,b))] in line}
                     for a in points}
        assert all(len(v)==3 for v in neighbors.values())
        wedges = [(a,b,len(neighbors[a]&neighbors[b])) for a,b in combinations(points,2)]
        triangles = sum(k for a,b,k in wedges if b in neighbors[a])//3
        squares = sum(k*(k-1)//2 for _,_,k in wedges)//2
        hist[triangles,squares] += 1
    return hist
for name,rows,expected in (("noncyclic",noncyclic,(32,54)),("cyclic",cyclic,(52,39))):
    hist = cubic_spectra(rows)
    totals = tuple(sum(k[j]*n for k,n in hist.items()) for j in (0,1))
    assert totals == expected
    print(name, sorted(hist.items()), totals)
