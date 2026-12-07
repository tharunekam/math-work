"""Certify exactly which triangle subfamilies fold in each sharp host."""
import argparse
from itertools import combinations
import json
from pathlib import Path

from critical_shadow import graph6, triangles


def row_basis(rows):
    """A triangular basis with pivots in decreasing coordinate order."""
    basis = {}
    for word in rows:
        while word:
            pivot = word.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = word
                break
            word ^= basis[pivot]
    return sorted(basis.items(), reverse=True)


def reduce_word(word, basis):
    for pivot, row in basis:
        if word & (1 << pivot):
            word ^= row
    return word


def linear_fold(rows, labels):
    """Find two binary edge cochains vanishing on the rows, jointly nonzero."""
    basis = row_basis(rows)
    pivots = {p for p, _ in basis}
    free = [i for i in range(labels) if i not in pivots]
    columns = []
    for i in range(labels):
        word = reduce_word(1 << i, basis)
        columns.append(sum(((word >> j) & 1) << p for p, j in enumerate(free)))
    d = len(free)
    for first_color_bit in range(1 << d):
        # A column annihilated by the first functional must have second bit 1.
        equations = {}
        for col in columns:
            if (col & first_color_bit).bit_count() % 2:
                continue
            rhs = 1
            while col:
                pivot = col.bit_length() - 1
                if pivot not in equations:
                    equations[pivot] = (col, rhs)
                    break
                prior, prior_rhs = equations[pivot]
                col ^= prior
                rhs ^= prior_rhs
            if not col and rhs:
                break
        else:
            second_color_bit = 0
            for pivot, (col, rhs) in sorted(equations.items()):
                if (col & second_color_bit).bit_count() % 2 != rhs:
                    second_color_bit |= 1 << pivot
            colors = [
                (c & first_color_bit).bit_count() % 2 + 2 * ((c & second_color_bit).bit_count() % 2)
                for c in columns
            ]
            if not all(colors):
                raise AssertionError("linear solver returned a zero label")
            return colors
    raise ValueError("nonspanning face family unexpectedly has no folding")


def verify_host(code):
    graph = graph6(code.encode())
    edges = [(u, v) for u, v in combinations(range(len(graph)), 2) if graph[u] & (1 << v)]
    if len(edges) != 29:
        return None
    index = {edge: i for i, edge in enumerate(edges)}
    faces = [tuple(index[e] for e in combinations(t, 2)) for t in triangles(graph)]
    rows = [sum(1 << e for e in face) for face in faces]
    rank = len(row_basis(rows))
    cycle_dimension = len(edges) - len(graph) + 1
    full = (1 << len(rows)) - 1
    flats = set()
    bases = 0
    if rank < cycle_dimension:
        flats.add(full)
    else:
        for selection in combinations(range(len(rows)), cycle_dimension):
            if len(row_basis(rows[i] for i in selection)) == cycle_dimension:
                bases += 1
        for selection in combinations(range(len(rows)), cycle_dimension - 1):
            basis = row_basis(rows[i] for i in selection)
            if len(basis) != cycle_dimension - 1:
                continue
            flat = sum(1 << j for j, row in enumerate(rows) if not reduce_word(row, basis))
            flats.add(flat)
    certificates = []
    for flat in sorted(flats):
        active = [i for i in range(len(rows)) if flat & (1 << i)]
        colors = linear_fold([rows[i] for i in active], len(edges))
        for i in active:
            if sorted(colors[j] for j in faces[i]) != [1, 2, 3]:
                raise AssertionError("printed colouring does not fold a required triangle")
        certificates.append([flat, "".join(map(str, colors))])
    return {"graph6": code, "triangles": len(rows), "triangle_rank": rank,
            "triangle_bases": bases, "maximal_folding_subsets": certificates}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    records = []
    for code in args.catalogue.read_text().splitlines():
        analysis = verify_host(code)
        if analysis is not None:
            records.append(analysis)
    args.certificates.write_text(json.dumps(records, separators=(",", ":")) + "\n")
    for h in records:
        print(h["graph6"], h["triangles"], h["triangle_rank"], h["triangle_bases"],
              len(h["maximal_folding_subsets"]))
    print("triangle bases", sum(h["triangle_bases"] for h in records))
    print("maximal folding families", sum(len(h["maximal_folding_subsets"]) for h in records))


if __name__ == "__main__":
    main()
