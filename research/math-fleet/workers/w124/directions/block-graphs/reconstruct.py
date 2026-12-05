"""Recover all pencil decompositions of a finite block-intersection graph."""
from collections import Counter
from itertools import combinations
import argparse
import json
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def uniform_cliques(neighbors, size):
    """List all size-cliques. Greedy independent sets color each search suffix."""
    answer = []
    nodes = 0

    def visit(chosen, remaining, required):
        nonlocal nodes
        nodes += 1
        order = []
        todo = remaining
        color = 0
        while todo:
            color += 1
            available = todo
            while available:
                bit = available & -available
                v = bit.bit_length() - 1
                order.append((color, v))
                todo ^= bit
                available &= todo & ~neighbors[v]
        for bound, v in reversed(order):
            if bound < required:
                return
            current = chosen | 1 << v
            if required == 1:
                answer.append(current)
            else:
                visit(current, remaining & neighbors[v], required - 1)
            remaining ^= 1 << v

    visit(0, (1 << len(neighbors)) - 1, size)
    return answer, nodes


def reconstruct(blocks, v):
    n = len(blocks)
    k = len(blocks[0])
    assert len(set(blocks)) == n and all(len(b) == k for b in blocks)
    universe = set(range(v))
    assert Counter(p for b in blocks for p in combinations(sorted(b), 2)) == Counter(combinations(range(v), 2))
    pencils = [sum(1 << i for i, b in enumerate(blocks) if x in b) for x in range(v)]
    r = pencils[0].bit_count()
    assert all(p.bit_count() == r for p in pencils) and set.union(*(set(b) for b in blocks)) == universe
    neighbors = [sum(1 << j for j, c in enumerate(blocks) if i != j and b & c) for i, b in enumerate(blocks)]
    edges = [(i, j) for i in range(n) for j in bits(neighbors[i]) if i < j]
    edge_number = {a: j for j, a in enumerate(edges)}
    cliques, clique_nodes = uniform_cliques(neighbors, r)
    assert len(cliques) == len(set(cliques)) and set(pencils) <= set(cliques)
    used_edges = []
    by_edge = [0]*len(edges)
    for j, clique in enumerate(cliques):
        indices = [edge_number[p] for p in combinations(bits(clique), 2)]
        used_edges.append(sum(1 << t for t in indices))
        for t in indices:
            by_edge[t] |= 1 << j
    conflicting = []
    for used in used_edges:
        overlap = 0
        for t in bits(used):
            overlap |= by_edge[t]
        conflicting.append(overlap)
    solutions = []
    cover_nodes = 0

    def cover(partial, missing, available):
        nonlocal cover_nodes
        cover_nodes += 1
        if not missing:
            assert len(partial) == v
            points = [cliques[j] for j in partial]
            restored = [tuple(j for j,p in enumerate(points) if p >> i & 1) for i in range(n)]
            assert all(len(b) == k for b in restored)
            assert Counter(p for b in restored for p in combinations(b, 2)) == Counter(combinations(range(v), 2))
            solutions.append((set(points) == set(pencils), restored))
            return
        choices = min((by_edge[t] & available for t in bits(missing)), key=int.bit_count)
        for j in bits(choices):
            cover(partial + [j], missing ^ used_edges[j], available & ~conflicting[j])

    cover([], (1 << len(edges)) - 1, (1 << len(cliques)) - 1)
    assert sum(original for original, _ in solutions) == 1
    receipt = dict(points=v, blocks=n, block_size=k, pencil_size=r, edges=len(edges),
                   clique_nodes=clique_nodes, cliques=len(cliques), original_pencils=len(pencils),
                   eligible_per_edge=dict(sorted(Counter(mask.bit_count() for mask in by_edge).items())),
                   cover_nodes=cover_nodes, decompositions=len(solutions))
    return receipt, [rows for original, rows in solutions if not original]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tables', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    fano = [frozenset((t+d) % 7 for d in (0, 1, 3)) for t in range(7)]
    small, _ = reconstruct(fano, 7)
    assert small['cliques'] == 35 and small['decompositions'] == 30
    (args.out/'Fano.json').write_text(json.dumps(small, indent=2) + '\n')
    tables = [frozenset(int(x)-1 for x in line.split()) for line in args.tables.read_text().splitlines()]
    assert len(tables) == 429
    for i in range(3):
        r, other = reconstruct(tables[143*i:143*(i+1)], 66)
        print(i+1, r, flush=True)
        (args.out/f'design-{i+1}.json').write_text(json.dumps(r, indent=2) + '\n')
        if other:
            (args.out/f'alternatives-{i+1}.json').write_text(json.dumps(other) + '\n')


if __name__ == '__main__':
    main()
