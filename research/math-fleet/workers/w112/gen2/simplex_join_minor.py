"""Construct the signed join minor from integer expressions for every coordinate unit."""
from itertools import combinations
from onepoint_replay import determinant


def parts(n):
    return [{i} for i in range(n)]


def merge(classes, i, j):
    a = next(block for block in classes if i in block)
    b = next(block for block in classes if j in block)
    if a is b:
        return False
    classes.remove(b)
    a.update(b)
    return True


def certificate(A, coefficients):
    f = len(A[0])
    assert all(len(r) == f and all(abs(x) <= 1 for x in r) for r in A)
    assert len(coefficients) == f
    layers, private = [], []
    for color, word in enumerate(coefficients):
        copies = [(r, 1 if c > 0 else -1) for r, c in enumerate(word) for _ in range(abs(c))]
        edges = []
        root = None
        for h in range(f):
            signs = [direction*A[r][h] for r, direction in copies]
            pos = [i for i, v in enumerate(signs) if v == 1]
            neg = [i for i, v in enumerate(signs) if v == -1]
            assert len(pos)-len(neg) == int(color == h)
            if h == color:
                root = pos.pop()
            edges.extend((i, j, h) for i, j in zip(pos, neg))
        blocks = parts(len(copies))
        forest = [(i,j,h) for i,j,h in edges if merge(blocks,i,j)]
        component = next(block for block in blocks if root in block)
        index = {}
        for node in sorted(component):
            index[node] = len(layers)
            layers.append(copies[node])
        private += [(index[i], index[j], h) for i, j, h in forest if i in component]
    t = len(layers)
    # For each original column, connect all slots within each prescribed part.
    coordinate = lambda i, h: f*i+h
    matrix = []
    for h in range(f):
        pairs = [[i,j] for i,j,c in private if c == h]
        claimed = [slot for group in pairs for slot in group]
        assert len(claimed) == len(set(claimed))
        principal = [i for i in range(t) if i not in claimed]
        assert principal
        for group in pairs + [principal]:
            for i in group[1:]:
                row = [0]*(t*f)
                row[coordinate(group[0],h)] = -1
                row[coordinate(i,h)] = 1
                matrix.append(row)
    for i,(r,direction) in enumerate(layers):
        row = [0]*(t*f)
        for h in range(f):
            row[coordinate(i,h)] = direction*A[r][h]
        matrix.append(row)
    assert len(matrix) == t*f
    det = determinant(matrix)
    assert abs(det) == 1
    return dict(columns=f, layers=t, chosen_rows=len(matrix), determinant=det)


if __name__ == "__main__":
    # Abstract signed-unit array: the complete list of old maximal minors is nonunit.
    A = [[-1,-1,0,1],[-1,-1,-1,-1],[0,-1,1,-1],[1,-1,0,0],[1,0,-1,-1]]
    dets = [determinant([row for i,row in enumerate(A) if i != skip]) for skip in range(len(A))]
    assert dets == [6,4,3,5,7]
    coords = [[-2,1,-1,2,-2],[-2,1,-1,1,-2],[1,-1,1,-1,1],[3,-2,1,-2,3]]
    print("signed array:", dets, certificate(A, coords))
    # Actual oriented boundaries of a pair of triangles on 012 and 123.
    triangles = [(0,1,2),(1,2,3)]
    edges = sorted({e for t in triangles for e in combinations(t,2)})
    B = [[sum((-1)**i for i in range(3) if t[:i]+t[i+1:]==e) for t in triangles] for e in edges]
    # The shared edge and two one-sided edges realize the units with row cancellation.
    shared = edges.index((1,2))
    coeff = []
    for h, opposite in [(0,(1,3)), (1,(0,2))]:
        word = [0]*len(edges)
        word[shared] = 1
        word[edges.index(opposite)] = 1
        coeff.append(word)
    print("two oriented triangles:", certificate(B, coeff))
