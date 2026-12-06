"""A 335-edge tetrahedron-free family on sixteen vertices."""
from itertools import combinations

def family():
    blocks = [0]*5 + [1]*5 + [2]*6
    edges = set()
    for edge in combinations(range(16), 3):
        colors = [blocks[i] for i in edge]
        if len(set(colors)) == 3 or any(colors.count(i) == 2 and colors.count((i+1) % 3) == 1 for i in range(3)):
            edges.add(edge)
    return edges

if __name__ == '__main__':
    edges = family()
    assert len(edges) == 335
    fours = list(combinations(range(16), 4))
    assert all(any(triple not in edges for triple in combinations(quad, 3)) for quad in fours)
    print(f'{len(edges)} ordinary triples; {len(fours)} four-sets; zero tetrahedra.')
