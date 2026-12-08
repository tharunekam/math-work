"""Independently certify a Q7 two-coordinate lexicographic optimum with positive face defect.

Python 3.10+ standard library. Bit t of masks[d] selects the edge from the t-th
(in increasing order) vertex with bit d clear to that vertex with bit d set.
There is no random choice, optimization solver, time limit, or truncation.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

N = 7
V = 1 << N
MASKS = (0xB67BEBE17EBEB16B, 0xE31DBEBB27D7E73D, 0x9EDB7977EB6B7BD6,
         0xF7F6673CD764EDFB, 0xE51B69CDDA9627CE, 0x98F7EBDEF93CFB9B,
         0xB669799669969669)


def edge(v, d):
    return (d, v & ~(1 << d))


layer = [[v for v in range(V) if v & (1 << d) == 0] for d in range(N)]
kept = {(d, v) for d in range(N) for t, v in enumerate(layer[d]) if MASKS[d] >> t & 1}
faces = [(edge(v, i), edge(v ^ (1 << j), i), edge(v, j), edge(v ^ (1 << i), j))
         for i, j in combinations(range(N), 2) for v in range(V) if v & ((1 << i) | (1 << j)) == 0]


def face_counts(graph):
    counts = Counter()
    for a, b, c, d in faces:
        parallel = (int(a in graph) + int(b in graph), int(c in graph) + int(d in graph))
        counts[tuple(sorted(parallel))] += 1
    return counts


def subproblem(d, f, fbit, fixed):
    """Conflict graph in one slice, bounded only by faces involving a fixed direction."""
    vertices = [v for v in layer[d] if (v >> f) & 1 == fbit]
    vertex_set = set(vertices)
    left = [v for v in vertices if v.bit_count() % 2 == 0]
    right = sorted(vertex_set.difference(left))
    right_index = {v: j for j, v in enumerate(right)}
    adjacency = []
    for v in left:
        neighbors = 0
        for k in range(N):
            if k not in (d, f) and edge(v, k) in fixed and edge(v ^ (1 << d), k) in fixed:
                neighbors |= 1 << right_index[v ^ (1 << k)]
        adjacency.append(neighbors)
    # Every independent set is precisely L plus a subset of R \ N(L).
    all_right = (1 << len(right)) - 1
    allowed = [all_right] * (1 << len(left))
    maximum = len(right)
    for bits in range(1, 1 << len(left)):
        low = bits & -bits
        allowed[bits] = allowed[bits ^ low] & ~adjacency[low.bit_length() - 1]
        maximum = max(maximum, bits.bit_count() + allowed[bits].bit_count())
    return (maximum, d, left, right, allowed)


def expand(part, deficit):
    """Group all locally independent subsets within `deficit` of this block’s maximum."""
    maximum, d, left, right, allowed = part
    threshold = maximum - deficit
    groups = defaultdict(list)
    for bits, permit in enumerate(allowed):
        size = bits.bit_count() + permit.bit_count()
        if size < threshold:
            continue
        a = {edge(v, d) for j, v in enumerate(left) if bits >> j & 1}
        b = [edge(v, d) for j, v in enumerate(right) if permit >> j & 1]
        full = a.union(b)
        for omit in range(min(size - threshold, len(b)) + 1):
            for subset in combinations(b, omit):
                groups[size - omit].append(frozenset(full.difference(subset)))
    return groups


def check_pair(i, j):
    fixed = {(d, v) for d, v in kept if d not in (i, j)}
    required = len(kept) - len(fixed)
    parts = [subproblem(d, f, side, fixed) for d, f in ((i,j), (j,i)) for side in (0,1)]
    slack = sum(p[0] for p in parts) - required
    # If a completion preserves or increases cardinality, no one block can lose more than slack.
    groups = [expand(part, slack) for part in parts]
    mixed = [face for face in faces if face[0][0] == i and face[2][0] == j]
    seen_original = False
    census = Counter()
    for sizes in product(*(blocks.keys() for blocks in groups)):
        size = sum(sizes)
        if size < required:
            continue
        for blocks in product(*(group[s] for group, s in zip(groups, sizes))):
            choices = frozenset().union(*blocks)
            if any(all(e in choices for e in face) for face in mixed):
                continue
            graph = fixed.union(choices)
            # Independently count all 672 squares in each feasible competitor, including fixed squares.
            counts = face_counts(graph)
            assert counts[2, 2] == 0
            D = counts[0, 0] - counts[0, 2]
            census[len(graph), D] += 1
            seen_original |= graph == kept
    assert seen_original
    assert all(e == len(kept) and d >= 2 for (e, d) in census)
    print(f'{i} {j}: slack={slack}; (edge count, D): {dict(sorted(census.items()))}',flush=True)
    return census


if __name__ == '__main__':
    counts = face_counts(kept)
    print('Edges',len(kept),'per direction',[len([1 for i, _ in kept if i == d]) for d in range(N)])
    print('Square counts by sorted parallel multiplicities',sorted(counts.items()))
    assert len(kept) == 286 and sum(counts.values()) == 672
    assert counts[2,2] == 0 and counts[0,0] - counts[0,2] == 2
    all_censuses = [check_pair(i,j) for i,j in combinations(range(N), 2)]
    print('Verified all',len(all_censuses),'two-direction replacements.')
