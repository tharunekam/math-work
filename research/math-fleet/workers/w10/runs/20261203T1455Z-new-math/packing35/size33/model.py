"""Unrestricted V-pentomino packing on a 33-square with at most 14 holes.

No corner catalog, symmetry restriction, signed-stripe lemma, or fixed hole
is assumed. Totalizer is copied verbatim from ../totalizer_model.py; this
module does not import or construct that file's size-35 research instance.
"""
from itertools import combinations

N = 33
TARGET_TILES = 215
MAX_HOLES = N * N - 5 * TARGET_TILES


class Totalizer:
    def __init__(self,num,clauses,cap=16):
        self.n=num;self.cs=clauses;self.cap=cap;self.nodes=[]
    def merge(self,a,b):
        if not a:return b
        if not b:return a
        n=min(self.cap,len(a)+len(b))
        c=list(range(self.n+1,self.n+n+1));self.n+=n
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if 1<=i+j<=n:
                    self.cs.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[c[i+j-1]])
                if i+j+1<=n:
                    self.cs.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-c[i+j]])
        self.cs.extend([[-c[i],c[i-1]] for i in range(1,n)])
        self.nodes.append((a,b,c))
        return c
    def count(self,lits):
        if len(lits)<=1:return lits
        k=len(lits)//2
        return self.merge(self.count(lits[:k]),self.count(lits[k:]))


def cells(tile):
    row, col, a, b = tile
    return frozenset([(row + 2*a, col + k) for k in range(3)] +
                     [(row + k, col + 2*b) for k in range(3)])


def build():
    tiles = [(row, col, a, b)
             for row in range(N-2) for col in range(N-2)
             for a in range(2) for b in range(2)]
    board = [(row, col) for row in range(N) for col in range(N)]
    incident = {point: [] for point in board}
    shapes = set()
    for variable, tile in enumerate(tiles, 1):
        shape = cells(tile)
        assert len(shape) == 5
        assert all(0 <= r < N and 0 <= c < N for r, c in shape)
        assert shape not in shapes
        shapes.add(shape)
        for point in shape:
            incident[point].append(variable)
    assert len(tiles) == len(shapes) == 3844
    holes = {point: len(tiles)+i+1 for i, point in enumerate(board)}
    clauses = []
    for point in board:
        covering = incident[point] + [holes[point]]
        clauses.append(covering)
        clauses.extend([[-a, -b] for a, b in combinations(covering, 2)])
    physical_clause_count = len(clauses)
    counter = Totalizer(len(tiles)+len(board), clauses, cap=MAX_HOLES+1)
    thresholds = counter.count(list(holes.values()))
    assert len(thresholds) == 15 and MAX_HOLES == 14
    clauses.append([-thresholds[MAX_HOLES]])
    return {
        'tiles': tiles, 'holes': holes, 'variables': counter.n,
        'clauses': clauses, 'thresholds': thresholds,
        'physical_clause_count': physical_clause_count,
        'counter_node_count': len(counter.nodes),
    }
