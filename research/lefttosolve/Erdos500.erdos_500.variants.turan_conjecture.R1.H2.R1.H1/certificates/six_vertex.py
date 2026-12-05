"""Exhaust the six-vertex complementary 3-graphs in Razborov, SIDMA 24 (2010), Table 1."""
from itertools import combinations, permutations
from pathlib import Path
import json

TRIPLES = tuple(combinations(range(6), 3))
EDGE = {triple: 1 << j for j, triple in enumerate(TRIPLES)}
QUADS = [sum(EDGE[t] for t in combinations(q, 3)) for q in combinations(range(6), 4)]
PERMS = tuple(permutations(range(6)))
DATA = Path(__file__).resolve().parent
PUBLISHED = [int(row) for row in (DATA / "table1.txt").read_text().splitlines()]


def admissible(mask):
    return all((mask & quad).bit_count() in (1, 2, 4) for quad in QUADS)


def orbit(mask):
    edges = [triple for triple in TRIPLES if mask & EDGE[triple]]
    return {sum(EDGE[tuple(sorted((p[a], p[b], p[c])))] for a, b, c in edges) for p in PERMS}


def census():
    classes = []
    labeled = set()
    for i, rep in enumerate(PUBLISHED, start=1):
        copies = orbit(rep)
        assert admissible(rep) and copies.isdisjoint(labeled), i
        assert all(admissible(mask) for mask in copies), i
        labeled.update(copies)
        classes.append(dict(paper_index=i, table1_mask=rep, least_mask=min(copies), labeled=len(copies)))
    total = 0
    for mask in range(1 << len(TRIPLES)):
        passes = admissible(mask)
        assert passes == (mask in labeled), mask
        total += passes
    return dict(encoding="least significant bit first in lexicographic order of triples of 0..5",
                tested=1 << len(TRIPLES), admissible_labeled=total, isomorphism_classes=len(classes),
                classes=classes)


if __name__ == "__main__":
    result = census()
    print(json.dumps(result, indent=2))
