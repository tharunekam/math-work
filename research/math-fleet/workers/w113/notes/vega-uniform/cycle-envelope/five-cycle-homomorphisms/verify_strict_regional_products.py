"""Check the equality case in the original W113 endpoint-mixture certificates.

All row operations are over the rationals, implemented by primitive integer
elimination. A branch is left unresolved whenever these necessary equality
conditions permit it. The weak inequalities themselves come from the original
coefficient-by-coefficient endpoint verifier.
"""
import argparse
from fractions import Fraction
from functools import reduce
import hashlib
import importlib.util
import json
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[3]
BINDINGS = {
    "endpoints-cell01.json": "d640c3fdf935aa1bad22aad9ea6bc01a19b781c1cb5bdd049ab43ee88d24bc51",
    "endpoints-cell05.json": "1ab057dfe41ff82a26e0829d8aceac10c762982dd1f304034ea579300b537ffe",
}


def primitive(row):
    common = reduce(gcd, row, 0)
    return tuple(x // common for x in row) if common > 1 else tuple(row)


def remainder(row, basis):
    for pivot, vector in basis:
        factor = row[pivot]
        if factor:
            row = primitive([x * vector[pivot] - factor * y for x, y in zip(row, vector)])
    return row


def equality_basis(vectors):
    basis = []
    for vector in vectors:
        row = remainder(vector, basis)
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is None:
            continue
        if row[pivot] < 0:
            row = tuple(-x for x in row)
        basis.append((pivot, row))
        basis.sort(key=lambda p: p[0])
    return basis


def sign(row, positive):
    if not any(row):
        return "zero"
    if all(x >= 0 for x in row) and any(row[i] > 0 for i in positive):
        return "positive"
    if all(x <= 0 for x in row) and any(row[i] < 0 for i in positive):
        return "negative"
    return "undetermined"


def exclude_equality(rows, terms, support, positive_support=None):
    """Use only the stated nonnegative coordinates and mandatory positive ones."""
    active = [i for i in range(13) if (support >> i) & 1]
    if positive_support is None:
        positive_support = support
    positive = [k for k, i in enumerate(active) if (positive_support >> i) & 1]
    vectors = [tuple(row[i] for i in active) for row in rows]
    assert rows[:13] == [[int(i == j) for j in range(13)] for i in range(13)]
    assert positive and positive_support & ~support == 0
    pairs = []
    forced = set()
    for term in terms:
        coefficient = Fraction(term[-1])
        assert coefficient >= 0
        if not coefficient:
            continue
        if term[0] == "density":
            continue
        left, right, _ = term
        if left == "square":
            forced.add(len(vectors))
            vectors.append(tuple(right[i] for i in active))
        else:
            assert 0 <= left <= right < len(rows)
            pairs.append((left, right))
            if left == right:
                forced.add(left)

    def search(zero):
        basis = equality_basis(vectors[i] for i in sorted(zero))
        values = [sign(remainder(v, basis), positive) for v in vectors]
        if "negative" in values[:len(rows)]:
            return True
        if any(values[active[k]] == "zero" for k in positive):
            return True
        added = set()
        branch = None
        for i, j in pairs:
            x, y = values[i], values[j]
            if x == "zero" or y == "zero":
                continue
            if x == y == "positive":
                return True
            if x == "positive":
                added.add(j)
            elif y == "positive":
                added.add(i)
            elif branch is None:
                branch = (i, j)
        if added - zero:
            return search(zero | added)
        if branch is None:
            return False
        i, j = branch
        return search(zero | {i}) and search(zero | {j})

    return search(forced)


def leaves(tree):
    def visit(path, rows):
        node = tree["nodes"][path]
        if node["kind"] == "empty":
            return
        if node["kind"] == "split":
            cut = [2 * ((node["mask"] >> i) & 1) - 1 for i in range(13)]
            yield from visit(path + "0", rows + [[-v for v in cut]])
            yield from visit(path + "1", rows + [cut])
            return
        assert node["kind"] == "endpoint_mixture"
        yield path, rows, node["terms"]

    yield from visit("", tree["base"])


def read_json(path):
    return json.loads(path.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exact-supports", action="store_true",
                        help="also eliminate each literal positive support separately")
    args = parser.parse_args()
    certs = read_json(HERE / "six-positive-templates.json")
    supports = [row["support"] for row in certs["maps"]]
    minimal = [m for m in supports if m.bit_count() == 9]
    residual = [m for m in range(8192) if any(m & f == f for f in minimal)]
    assert len(minimal) == 19 and residual == supports

    checker_path = WORKER / "cells" / "verify_endpoints.py"
    spec = importlib.util.spec_from_file_location("original_endpoints", checker_path)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    receipt = {}
    for name, digest in BINDINGS.items():
        path = WORKER / "cells" / name
        raw = path.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        original = checker.check(path)
        assert original["whole_cell"]
        case_count = 0
        fixed_count = 0
        product_count = 0
        least = None
        for leaf, rows, terms in leaves(json.loads(raw)):
            assert max(abs(x) for row in rows for x in row) <= 39
            for i, j, weight in terms:
                assert isinstance(i, int) and isinstance(j, int)
                q = Fraction(weight)
                assert q > Fraction(1, 250_000)
                least = q if least is None else min(least, q)
                product_count += 1
            for core in minimal:
                if not exclude_equality(rows, terms, 8191, core):
                    raise ValueError((name, leaf, "mandatory positive core", core))
                case_count += 1
            if args.exact_supports:
                for mask in supports:
                    if not exclude_equality(rows, terms, mask):
                        raise ValueError((name, leaf, "exact support", mask))
                    fixed_count += 1
        receipt[name] = {"original_source_sha256": digest,
                         "original_closed_leaves": original["closed_leaves"],
                         "original_endpoint_policies": original["exact_endpoint_policies"],
                         "positive_product_terms": product_count,
                         "least_positive_product_coefficient": str(least),
                         "positive_core_exclusions": case_count,
                         "exact_support_exclusions": fixed_count}
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
