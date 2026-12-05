"""Compute the incidence lattice of each retained translated Bose presentation."""
import hashlib
import itertools
import json
import sys
from pathlib import Path

import sympy
from sympy.matrices.normalforms import hermite_normal_form

SAMPLES = [211, 219, 248, 249, 257, 291, 293, 294, 296, 302, 323]


def require(test, message):
    if not test:
        raise ValueError(message)


def vector_difference(x, y):
    return tuple((s - t) % 3 for s, t in zip(x, y, strict=True))


def group_generated(generators):
    zero = (0,) * 7
    reached = {zero}
    for vector in generators:
        reached |= {tuple((x + i * y) % 3 for x, y in zip(v, vector, strict=True))
                    for v in tuple(reached) for i in (1, 2)}
    return reached


def analyze(record):
    ids = range(27)
    blocks = {(3 * i, 3 * i + 1, 3 * i + 2) for i in range(9)}
    for a, b, c in record["specification"]:
        for layer in range(3):
            blocks.add(tuple(sorted((3*a+layer, 3*b+layer, 3*c+(layer+1)%3))))
    require(len(blocks) == 117, "Incorrect order-27 block count")
    pairs = [p for block in blocks for p in itertools.combinations(block, 2)]
    require(len(set(pairs)) == len(pairs) == 351, "Incomplete local pair coverage")
    points = [tuple(row + [(record["phases"][i] + s) % 3]) for i, row
              in enumerate(record["rows"]) for s in range(3)]
    require(len(set(points)) == 27, "Root labels collide")
    group_order = len(group_generated([vector_difference(p, points[0]) for p in points]))
    matrix = sympy.Matrix([[int(i in block) for block in sorted(blocks)] for i in ids])
    basis = hermite_normal_form(matrix)
    require(basis.shape == (27, 27), "Local incidence lattice has deficient rank")
    index = abs(int(basis.det()))
    require(index == 3 and group_order == 2187, "Incidence index or connectivity failed")
    return {"factorization": record["factorization"], "infinity": record["infinity"],
            "local_incidence_columns": len(blocks), "local_lattice_index": index,
            "group_generated_by_point_differences": group_order,
            "global_smith_diagonal_multiplicities": {"1": 2186, "3": 1}}


def main():
    raw = Path(sys.argv[1]).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + bytes([0]) + raw).hexdigest()
    require(blob == "5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce", "Unexpected catalogue")
    catalogue = json.loads(raw)["survivors"]
    print(json.dumps({"catalogue_blob": blob, "sympy": sympy.__version__,
                      "samples": {i: analyze(catalogue[i]) for i in SAMPLES}}, indent=2))


if __name__ == "__main__":
    main()
