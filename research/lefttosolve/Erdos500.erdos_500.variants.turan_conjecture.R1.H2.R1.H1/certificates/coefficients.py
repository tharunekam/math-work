"""Check all five columns of Razborov's Table 3 using exact induced-flag counts.

A row is a uniform random ordering of the six labeled vertices. For the
four-root terms, slots 0..3 are the ordered type and slots 4,5 the two disjoint
extensions. For the one-root term the pairs (1,2) and (3,4) are the disjoint
extensions of root 0; slot 5 is unused.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json

from six_vertex import DATA, EDGE, PERMS, PUBLISHED

# Drawings use the ordinary-graph convention of Figure 1: xy is drawn exactly
# when the complementary triple in the five-vertex hypergraph is an edge.
# In each picture A=top, B=middle left, C=middle right, D=bottom left,
# E=bottom right. The five digits identify the printed labels of A through E,
# with 5 standing for the unique unlabeled vertex.
ANGLE = "AB AC DE"
TRIANGLE = "AB AC BC DE"
STAR = "AB AC AD AE"
PATH = "AB AC BD CE"
CYCLE = "AB AC BD CE DE"
FAN = "AB AC BC BD BE"
HOURGLASS = "AB AC BC AD AE DE"
DOUBLE_FAN = "AD AE BD BE CD CE DE"

FIGURE3 = [
    ("43512", ANGLE), ("42513", ANGLE), ("41523", ANGLE),
    ("21345", ANGLE), ("31245", ANGLE), ("12345", ANGLE),
    ("12345", TRIANGLE), ("41523", STAR),
    ("32415", PATH), ("23415", PATH), ("31425", PATH),
    ("21435", PATH), ("13425", PATH), ("12435", PATH),
    ("34215", FAN), ("34125", FAN), ("24135", FAN),
]
FIGURE4 = [
    ("53412", ANGLE), ("53412", TRIANGLE), ("51234", DOUBLE_FAN),
    ("32514", PATH), ("42513", PATH), ("31524", PATH), ("41523", PATH),
    ("53412", PATH), ("54312", PATH),
    ("42513", CYCLE), ("32514", CYCLE), ("54312", FAN), ("53412", FAN),
    ("43512", HOURGLASS), ("34512", HOURGLASS),
]
ROOT_TRIPLES = tuple(combinations(range(4), 3))
ROOT_PAIRS = tuple(combinations(range(4), 2))
M1 = ((32,-4,-22,25),(-4,16,1,-13),(-22,1,17,-17),(25,-13,-17,27))
M2 = ((64,-20,6,-42,44),(-20,40,25,-41,-19),(6,25,28,-55,-1),
      (-42,-41,-55,131,-18),(44,-19,-1,-18,33))


def decode(labels, drawing):
    vertices = dict(zip("ABCDE", [int(x)-1 for x in labels], strict=True))
    assert set(vertices.values()) == set(range(5))
    triples = {tuple(sorted(set(range(5)) - {vertices[a], vertices[b]})) for a, b in drawing.split()}
    root = sum(1 << j for j, t in enumerate(ROOT_TRIPLES) if t in triples)
    extension = sum(1 << j for j, p in enumerate(ROOT_PAIRS) if p+(4,) in triples)
    return root, extension


def flags(figure, root_type):
    result = {}
    for i, row in enumerate(figure, start=1):
        root, extension = decode(*row)
        assert root == root_type and extension not in result, (i, root, extension)
        result[extension] = i
    return result


F = flags(FIGURE3,1)
G = flags(FIGURE4,3)


def f(i):
    return (int(i <= 3) - int(4 <= i <= 6),
            int(i <= 3) + 2*int(i == 7) - int(i == 8),
            int(9 <= i <= 14), int(15 <= i <= 17))


def g(i):
    return (int(i == 1) - int(i == 2), int(i == 1) - int(i == 3),
            int(4 <= i <= 7), int(8 <= i <= 9), int(12 <= i <= 13))


def g0(i):
    return (0,0,0,-1,1,1,-1,2,-2,2,-2,0,0,0,0)[i-1]


def rooted_g0(ext):
    bit = lambda a,b: (ext >> ROOT_PAIRS.index((a-1,b-1))) & 1
    return bit(1,3)+bit(2,4)-bit(1,4)-bit(2,3)


def form(matrix, left, right):
    return sum(x * m * y for x, row in zip(left,matrix) for m,y in zip(row,right))


def counts(mask):
    lhs9 = anti = q1_24 = q2_24 = 0
    rows = Counter()
    for p in PERMS:
        def edge(a,b,c):
            return int(bool(mask & EDGE[tuple(sorted((p[a],p[b],p[c])))]))
        lhs9 += (9 * edge(0,1,2)-4) * (1-edge(0,3,4))
        root = sum(edge(*trip) << j for j,trip in enumerate(ROOT_TRIPLES))
        if root not in (1,3):
            continue
        ext = [sum(edge(a,b,v) << j for j,(a,b) in enumerate(ROOT_PAIRS)) for v in (4,5)]
        ix,iy = [(F if root==1 else G)[e] for e in ext]
        rows[root,ix,iy] += 1
        if root==1:
            q1_24 += form(M1, f(ix), f(iy))
        else:
            anti += g0(ix)*g0(iy)
            q2_24 += form(M2, g(ix), g(iy))
    count = len(PERMS)
    columns = [Fraction(lhs9,9*count),Fraction(anti,count),Fraction(q1_24,24*count),Fraction(q2_24,24*count)]
    columns.append(columns[0]-columns[1]/2-columns[2]-columns[3])
    assert columns[-1]>=0, (mask,columns)
    return columns,rows


def certificate():
    assert all(g0(i) == rooted_g0(e) for e,i in G.items())
    published = [list(map(Fraction,s.split())) for s in (DATA/"table3.txt").read_text().splitlines()]
    assert len(published)==len(PUBLISHED)==34 and all(len(row)==5 for row in published)
    result = []
    errata = []
    for i,(mask,expected) in enumerate(zip(PUBLISHED,published),start=1):
        columns, _ = counts(mask)
        for j,(actual,printed) in enumerate(zip(columns,expected,strict=True),start=1):
            if actual != printed:
                errata.append((i,j,str(printed),str(actual)))
        result.append(dict(paper_index=i,mask=mask,columns=[str(v) for v in columns]))
    # The journal's H12, Q1 denominator is visibly 14404. The author's
    # preprint prints 1440. The journal's own slack 203/4320 also uses 1440.
    assert errata == [(12,3,"-103/14404","-103/1440")], errata
    return dict(permutations_per_graph=len(PERMS),checked_cells=5*len(result),
                matching_printed_cells=5*len(result)-len(errata),journal_erratum=errata,
                type1_extensions=[e for e in F], type2_extensions=[e for e in G], rows=result)


if __name__ == "__main__":
    print(json.dumps(certificate(),indent=2))
