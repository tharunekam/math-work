#!/usr/bin/env python3
"""Independent exact audit of frozen rational input and emitted integer data.

The encoder is not imported. We expand the original affine witness directly,
independently evaluate the integer checker, and compare all 196 entries.
This arithmetic audit is supplemental to the Lean kernel receipt.
"""
from fractions import Fraction as Q
import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
N = 14
MASKS = [1336, 2360, 2416, 2528, 2752, 4544, 4615, 4739, 4801,
         5127, 5376, 8711, 9223, 9230, 9244, 9272, 10296, 10752]


def audit(packet):
    original_file = HERE.parent / "inputs/verify.py"
    spec = importlib.util.spec_from_file_location("original_graph", original_file)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    edges = sorted((i, j) for i, j in original.vega_edges() if i < N and j < N)
    assert packet["edges"] == [list(e) for e in edges]
    assert len(edges) == 34
    maximal = []
    for m in range(1 << N):
        if any(m >> i & 1 and m >> j & 1 for i, j in edges):
            continue
        if all(m >> v & 1 or any((i == v and m >> j & 1) or
                                (j == v and m >> i & 1) for i, j in edges)
               for v in range(N)):
            maximal.append(m)
    assert maximal == MASKS
    expected_base = [[[-(m >> i & 1) for i in range(N)], "-2/5"] for m in MASKS]
    expected_base.append([[int(i < 8) for i in range(N)], "1/2"])
    expected_base.extend([[[int(k == 8) - int(k == j) for k in range(N)], "0"]
                          for j in [9, 11, 12]])
    assert packet["source_rows"][:22] == expected_base
    rows = packet["source_rows"]
    encoded = packet["integer_rows"]
    assert len(rows) == len(encoded)
    for (a, b0), row in zip(rows, encoded):
        b = Q(b0)
        d = b.denominator // math.gcd(40, b.denominator)
        assert row["scale"] == d
        assert row["row"] == [d * x for x in a]
        assert Q(row["beta"]) == 40 * d * b
        assert all(Q(40 * aa - row["beta"]) == 40 * d * (x - b)
                   for x, aa in zip(a, row["row"]))

    source_products, source_halves = packet["source_leaf"]
    integer = packet["integer_leaf"]
    den = integer["den"]
    assert type(den) is int and den > 0 and not integer["squares"]
    assert len(source_halves) == len(integer["halves"]) > 0
    products = [(i, j, Q(q)) for i, j, q in source_products if Q(q)]
    assert len(products) == len(integer["products"])
    scales = [1] * N + [r["scale"] for r in encoded]
    for (i, j, q), p in zip(products, integer["products"]):
        assert 0 <= i <= j < N + len(rows) and q > 0
        assert p["left"] == i and p["right"] == j and p["weight"] > 0
        assert Q(p["weight"], den) * scales[i] * scales[j] == q
    assert sum(h["weight"] for h in integer["halves"]) == den

    def capacity(mask, pivot, source, data, upper):
        original_mass = Q(0)
        original_terms = {}
        seen = set()
        for idx, qtext in source:
            assert type(idx) is int and 0 <= idx <= len(rows) and idx not in seen
            seen.add(idx)
            q = Q(qtext)
            if idx == 0:
                original_mass = q
            else:
                assert q >= 0
                if q:
                    original_terms[idx - 1] = q
        assert type(data["den"]) is int and data["den"] > 0
        assert Q(data["massCoeff"], data["den"]) == original_mass
        assert len(data["row"]) == len(data["coeff"]) == len(set(data["row"]))
        actual = {r: Q(c, data["den"]) * encoded[r]["scale"]
                  for r, c in zip(data["row"], data["coeff"])}
        assert actual == original_terms
        assert all(type(c) is int and c >= 0 for c in data["coeff"])
        indicator = [mask >> i & 1 for i in range(N)]
        target = [indicator[i] + int(i == pivot) if upper else -indicator[i]
                  for i in range(N)]
        threshold = 20 if upper else -20
        coeff = [data["massCoeff"] + sum(c * encoded[k]["row"][i]
                 for k, c in zip(data["row"], data["coeff"])) for i in range(N)]
        assert all(data["den"] * target[i] - coeff[i] >= 0 for i in range(N))
        bound = 40 * data["massCoeff"] + sum(c * encoded[k]["beta"]
                                             for k, c in zip(data["row"], data["coeff"]))
        assert bound - data["den"] * threshold >= 0

    for (mask, pivot, qtext, low, high), h in zip(source_halves, integer["halves"]):
        assert h["mask"] == mask and h["pivot"] == pivot
        assert 0 <= mask < 1 << N and 0 <= pivot < N and not mask >> pivot & 1
        assert h["weight"] > 0 and Q(h["weight"], den) == Q(qtext)
        capacity(mask, pivot, low, h["low"], False)
        capacity(mask, pivot, high, h["high"], True)

    # Rational matrix is formed from the original 34 undirected edges, without
    # using the generic energy2 formula or the emitted adjacency matrix.
    rational = [[Q(1, 25) for _ in range(N)] for _ in range(N)]
    normals = [[Q(i == j) for i in range(N)] for j in range(N)]
    normals += [[Q(x) - Q(b) for x in a] for a, b in rows]
    for a, b, q in products:
        for i in range(N):
            for j in range(N):
                rational[i][j] -= q * (normals[a][i] * normals[b][j] +
                                      normals[a][j] * normals[b][i]) / 2
    for mask, pivot, qtext, _, _ in source_halves:
        I = [mask >> i & 1 for i in range(N)]
        forms = [[Q(int(i == v and I[v])) for i in range(N)] for v in range(N)]
        forms[pivot] = [Q(1, 2) - x for x in I]
        q = Q(qtext)
        for i in range(N):
            for j in range(N):
                rational[i][j] -= q * sum(forms[u][i] * forms[v][j] +
                                          forms[v][i] * forms[u][j] for u, v in edges)

    # A separate implementation of the integer definition, using only encoded
    # integers, must match the rational matrix after the exact global scale.
    facets = [[40 * int(i == j) for i in range(N)] for j in range(N)]
    facets += [[40 * x - r["beta"] for x in r["row"]] for r in encoded]
    adjacency = [[int(tuple(sorted((i, j))) in edges) for j in range(N)] for i in range(N)]
    least = None
    nonzero = 0
    for i in range(N):
        for j in range(N):
            residual = 3200 * den
            residual -= 25 * sum(p["weight"] * (facets[p["left"]][i] * facets[p["right"]][j] +
                         facets[p["left"]][j] * facets[p["right"]][i]) for p in integer["products"])
            for h in integer["halves"]:
                ii, ij = h["mask"] >> i & 1, h["mask"] >> j & 1
                vi, vj = ii * adjacency[h["pivot"]][i], ij * adjacency[h["pivot"]][j]
                en2 = 2 * adjacency[i][j] * ii * ij - 2 * ii * vj - 2 * vi * ij + vi + vj
                residual -= 40000 * h["weight"] * en2
            assert residual >= 0
            assert Q(residual, 80000 * den) == rational[i][j]
            assert rational[i][j] >= 0
            least = residual if least is None else min(least, residual)
            nonzero += int(residual > 0)
    scaled_products = sum(scales[i] != 1 or scales[j] != 1 for i, j, _ in products)
    scaled_duals = sum(any(k > 0 and scales[N + k - 1] != 1 and Q(q) != 0 for k, q in side)
                       for half in source_halves for side in half[3:])
    return dict(status="passed", matrix_entries=196, nonzero_matrix_entries=nonzero,
                least_integer_residual=str(least), source_products=len(products),
                source_halves=len(source_halves), rows=len(rows),
                scaled_products_used=scaled_products, scaled_duals_used=scaled_duals,
                largest_row_scale=max(scales), leaf_denominator_digits=len(str(den)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("encoding", type=Path)
    args = p.parse_args()
    start = time.monotonic()
    raw = args.encoding.read_bytes()
    packet = json.loads(raw)
    frozen = args.encoding.parent / "source-region.json"
    assert hashlib.sha256(frozen.read_bytes()).hexdigest() == packet["source_region_sha256"]
    region = json.loads(frozen.read_bytes())
    assert packet["original_path"] == region["path"]
    assert packet["path"] == region["path"] + packet["suffix"]
    node = region["result"]
    signed = region["rows"].copy()
    for bit in packet["suffix"]:
        assert node[0] == "b" and bit in "01"
        a, b = node[1], Q(node[2])
        signed.append([a, str(b)] if bit == "0" else [[-x for x in a], str(-b)])
        node = node[3 + int(bit)]
    assert node[0] == "r" and packet["source_leaf"] == node[1]
    assert packet["source_rows"][22:] == signed
    result = audit(packet)
    result.update(scope="Arithmetic audit only; Lean receipt is separate",
                  path=packet["path"], encoding_sha256=hashlib.sha256(raw).hexdigest(),
                  source_region_sha256=packet["source_region_sha256"],
                  mirror_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  seconds=round(time.monotonic() - start, 6))
    target = args.encoding.parent / "mirror-verdict.json"
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
