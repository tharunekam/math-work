"""Independent Fraction replay of the conditional C5-neighborhood certificate.

No floating point arithmetic or numerical search code is imported. The output
has the extra hypothesis sum(w[i] for i outside the specified C5) <= 1/10.
"""
from fractions import Fraction as F
import argparse
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--graph-source", type=Path,
                    default=HERE.parent / "audit_1a4f/donor-original/verify.py")
args = parser.parse_args()
SOURCE = args.graph_source.resolve()
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667"
spec = importlib.util.spec_from_file_location("original_vega", SOURCE)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
edges = sorted(e for e in module.vega_edges() if max(e) < 14)
assert len(edges) == 34
raw = (HERE / "d0-c5-corner-exact.json").read_bytes()
packet = json.loads(raw)
assert packet["kind"] == "conditional-rlt-leaf"
assert packet["alpha"] == "2/5" and packet["mask"] == 16383
assert packet["heavy"] == list(range(8)) and packet["orientation"] == []
cycle = [0, 3, 6, 10, 11]
assert packet["cycle"] == cycle
assert {tuple(sorted(e)) for e in zip(cycle, cycle[1:] + cycle[:1])} == {
    e for e in edges if set(e) <= set(cycle)}
outside = [-int(i not in cycle) for i in range(14)]
assert packet["extra_region"] == {"row": outside, "lower_bound": "-1/10"}
identity = [tuple(int(i == j) for i in range(14)) for j in range(14)]
ones, zero = (1,) * 14, (0,) * 14
pairs = list(itertools.combinations_with_replacement(range(14), 2))


def independent(mask):
    return all(not (mask >> i & 1 and mask >> j & 1) for i, j in edges)


def vector(mask):
    return tuple(mask >> i & 1 for i in range(14))


maximal = [vector(m) for m in range(1 << 14) if independent(m) and
           all(m >> i & 1 or not independent(m | (1 << i)) for i in range(14))]
assert len(maximal) == 18
rows = [(tuple(-x for x in r), -F(2, 5)) for r in maximal]
rows += [(tuple(int(i < 8) for i in range(14)), F(1, 2))]
rows += [(tuple(outside), -F(1, 10))]
normals = identity + [tuple(F(x) - b for x in a) for a, b in rows]


def product(a, b):
    return [a[i] * b[j] if i == j else a[i] * b[j] + a[j] * b[i] for i, j in pairs]


def derive(target, dual):
    actual, bound, used = [F(0)] * 14, F(0), set()
    for index, value in dual:
        assert type(index) is int and 0 <= index <= len(rows) and index not in used
        used.add(index)
        q = F(value)
        if index == 0:
            a, b = ones, F(1)
        else:
            a, b = rows[index - 1]
            assert q >= 0
        actual = [x + q * c for x, c in zip(actual, a)]
        bound += q * b
    assert all(x <= y for x, y in zip(actual, target))
    return bound


terms, halves = packet["certificate"]
remainder = [F(x, 25) for x in product(ones, ones)]
for i, j, value in terms:
    assert type(i) is int and type(j) is int and 0 <= i <= j < len(normals)
    q = F(value)
    assert q >= 0
    remainder = [x - q * y for x, y in zip(remainder, product(normals[i], normals[j]))]
weight = F(0)
for mask, pivot, value, lower, upper in halves:
    assert type(mask) is int and 0 <= mask < 1 << 14
    assert type(pivot) is int and 0 <= pivot < 14 and not (mask >> pivot & 1)
    q = F(value)
    assert q > 0
    indicator = vector(mask)
    assert derive(tuple(-x for x in indicator), lower) >= -F(1, 2)
    assert derive(tuple(x + y for x, y in zip(indicator, identity[pivot])), upper) >= F(1, 2)
    forms = [identity[i] if indicator[i] else zero for i in range(14)]
    forms[pivot] = tuple(F(1, 2) - x for x in indicator)
    for i, j in edges:
        remainder = [x - 2 * q * y for x, y in zip(remainder, product(forms[i], forms[j]))]
    weight += q
assert weight == 1 and all(x >= 0 for x in remainder)
assert packet["counts"] == {"products": len(terms), "halves": len(halves)}
result = dict(status="passed", scope="Conditional C5 neighborhood only", alpha="2/5",
              cycle=cycle, outside_mass_upper_bound="1/10", ordered_energy_upper_bound="1/25",
              certificate_sha256=hashlib.sha256(raw).hexdigest(), edges=len(edges),
              maximal_independent_sets=len(maximal), products=len(terms), halves=len(halves),
              nonzero_monomial_residuals=sum(x > 0 for x in remainder),
              checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
print(json.dumps(result, indent=2))
(HERE / "d0-c5-corner-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
