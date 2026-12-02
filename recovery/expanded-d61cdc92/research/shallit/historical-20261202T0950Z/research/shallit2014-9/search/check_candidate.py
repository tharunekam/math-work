"""Exact integer determinant and nullvector certification of a supplied candidate.

This verifies one candidate; it does not establish novelty or prize eligibility.
"""
import argparse
from functools import reduce
from math import gcd, lcm
import json
import sympy
from word import checked_prefix

parser = argparse.ArgumentParser()
parser.add_argument("offset", type=int)
parser.add_argument("order", type=int)
args = parser.parse_args()
k, n = args.offset, args.order
assert k >= 0 and n >= 1
a = checked_prefix(k + 2*n - 1)
H = sympy.Matrix(n, n, lambda i, j: a[k+i+j])
det = H.det(method="domain-ge")
result = {"offset": k, "order": n, "determinant": str(det), "singular": det == 0}
if det == 0:
    vector = H.nullspace()[0]
    denominator = lcm(*(int(c.q) for c in vector))
    integers = [int(c * denominator) for c in vector]
    divisor = reduce(gcd, integers)
    integers = [c // divisor for c in integers]
    if next(c for c in integers if c) < 0:
        integers = [-c for c in integers]
    # Independently verify with only Python integer arithmetic and the generated word.
    products = [sum(integers[j]*a[k+i+j] for j in range(n)) for i in range(n)]
    assert any(integers) and products == [0]*n
    result.update({"kernel_vector": integers, "dot_products": products, "factor": a[k:]})
print(json.dumps(result))
