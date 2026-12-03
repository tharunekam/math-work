"""Exhaustive bounded search for binary-independent uniform stopping families.

A family is a collection of u-element sets. Every (u-1)-subset occurring in a
stopping family occurs at least twice. The boundary column of a set is its
collection of ridges, with coefficients in F2.
"""
from collections import Counter
from functools import lru_cache
from itertools import count
import argparse
import json
from pathlib import Path


@lru_cache(maxsize=32768)
def ridges(face):
    vertices = face
    result = []
    while vertices:
        bit = vertices & -vertices
        result.append(face ^ bit)
        vertices ^= bit
    return frozenset(result)


def search(uniformity, limit):
    visited = set()
    counts = Counter()
    u = uniformity
    start = (1 << u) - 1
    first = ridges(start)

    def visit(chosen, free, seen_ridges, vertices, basis):
        if not free:
            return sorted(chosen)
        if len(chosen) >= limit or len(free) > (limit - len(chosen)) * u:
            return None
        if chosen in visited:
            return None
        visited.add(chosen)
        counts[len(chosen)] += 1
        ridge = min(free)
        # Each completion must repair this ridge. All as-yet-unused labels
        # have the same role, so admit just the smallest fresh one.
        fresh = (vertices + 1) & ~vertices
        candidates = (vertices | fresh) & ~ridge
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            face = ridge | bit
            if face in chosen:
                continue
            column = ridges(face)
            residue = column
            while residue:
                pivot = max(residue)
                if pivot not in basis:
                    break
                residue = residue ^ basis[pivot]
            if not residue:
                continue
            new_basis = basis.copy()
            new_basis[pivot] = residue
            new_free = (free - column) | (column - seen_ridges)
            found = visit(chosen | {face}, new_free, seen_ridges | column, vertices | bit, new_basis)
            if found is not None:
                return found
        return None

    witness = visit(frozenset({start}), first, first, start, {max(first): first})
    return {'uniformity':u, 'max_facets':limit, 'visited':len(visited),
            'visits_by_depth':dict(sorted(counts.items())), 'witness':witness}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('uniformities', nargs='+', type=int)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    answers = []
    for u in args.uniformities:
        ans = search(u, max(2 * u, 3 * u - 3))
        print(u, ans['max_facets'], ans['visited'], ans['witness'], flush=True)
        answers.append(ans)
    args.output.write_text(json.dumps(answers, indent=2) + '\n')


if __name__ == '__main__':
    main()
