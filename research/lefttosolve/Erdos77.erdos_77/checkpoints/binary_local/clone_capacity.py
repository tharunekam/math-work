"""Compute exact twin-cloning capacities from forbidden subsets of old cliques."""
from itertools import combinations
from hashlib import sha256
from pathlib import Path
from random import Random
import json

def mask(indices):
    return sum(1 << i for i in indices)

def max_independent_subsets(n, forbidden):
    # For each allowed vertex set find a largest subset avoiding all forbidden sets.
    size = 1 << n
    bad = bytearray(size)
    for f in forbidden:
        bad[f] = 1
    for i in range(n):
        bit = 1 << i
        for start in range(bit, size, 2 * bit):
            for x in range(start, start + bit):
                bad[x] |= bad[x - bit]
    best = [x if not bad[x] else 0 for x in range(size)]
    for x in range(1, size):
        if not bad[x]:
            continue
        bits = x
        while bits:
            bit = bits & -bits
            y = best[x ^ bit]
            if best[x].bit_count() < y.bit_count():
                best[x] = y
            bits -= bit
    return bad, best

def color_cliques(n, edges):
    pairs = [mask(e) for e in combinations(range(n), 2)]
    cliques = [0]
    for i in range(n):
        bit = 1 << i
        neighbors = sum(1 << j for j in range(i) if bit + (1 << j) in edges)
        cliques += [x + bit for x in cliques if not (x & ~neighbors)]
    cap = max(x.bit_count() for x in cliques)
    maxima = [x for x in cliques if x.bit_count() == cap]
    unsat = sorted(x for x in pairs if x in edges and not any((x & m) == x for m in maxima))
    forbidden = set()
    for x in cliques:
        need = cap + 2 - x.bit_count()
        vertices = [i for i in range(n) if (1 << i) & x]
        if need <= len(vertices):
            forbidden.update(mask(s) for s in combinations(vertices, need))
    invalid, best = max_independent_subsets(n, forbidden)
    if unsat:
        _, indep = max_independent_subsets(n, unsat)
        cover = ((1 << n) - 1) ^ indep[-1]
    else:
        cover = 0
    return cap, maxima, unsat, cover, invalid, best

def vertices(x):
    return [i for i in range(x.bit_length()) if x & 1 << i]

def analyze(name, n, reds):
    all_pairs = {mask(e) for e in combinations(range(n), 2)}
    red, blue = [color_cliques(n, edges) for edges in (reds, all_pairs - reds)]
    g = (1 << n) - 1
    _, D, E = max((x.bit_count() + blue[5][g ^ x].bit_count(), x, blue[5][g ^ x])
                  for x in range(g+1) if not red[4][x])
    order = D.bit_count() + E.bit_count()
    caps = red[0] + blue[0]
    assert order <= caps + red[3].bit_count() + blue[3].bit_count()
    old = sorted(vertices(x) for x in reds)
    digest = sha256(json.dumps(old, separators=(',', ':')).encode()).hexdigest()
    if not red[2] and not blue[2]:
        opposite_union = max((a | b).bit_count() for a in red[1] for b in blue[1])
        assert order == opposite_union
    return dict(graph=name, vertices=n, red_edges=old, red_edge_list_sha256=digest,
                clique_caps=[red[0],blue[0]], number_of_maximum_cliques=[len(red[1]),len(blue[1])],
                unsaturated_edges=[[vertices(x) for x in y[2]] for y in (red,blue)],
                minimum_vertex_covers=[vertices(red[3]),vertices(blue[3])],
                maximum_cloned_vertices=order, red_twins=vertices(D), blue_twins=vertices(E),
                new_order=n+order, cap_sum=caps)

def residues(n):
    squares = {i*i % n for i in range(1,n)}
    return {mask((i,j)) for i,j in combinations(range(n),2) if (i-j) % n in squares}

def main():
    results = [analyze('quadratic_residues_mod_'+str(n), n, residues(n)) for n in (5,17)]
    rng = Random(77018)
    for attempt in range(100):
        n = 10
        edges = {mask(e) for e in combinations(range(n),2) if rng.getrandbits(1)}
        r = analyze('seed_77018_instance_'+str(attempt),n,edges)
        if r['cap_sum'] < r['maximum_cloned_vertices']:
            results.append(r)
            break
    print(json.dumps(results, indent=2, sort_keys=True))
if __name__ == '__main__':
    main()
