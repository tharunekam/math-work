"""Certify local lattice index 3 by explicit integer minors, independently of HNF."""
import hashlib
import itertools
import json
import math
import random
import sys
from pathlib import Path


def determinant(rows):
    a = [row[:] for row in rows]
    sign, prev = 1, 1
    for j in range(len(a) - 1):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            sign = -sign
            a[j], a[pivot] = a[pivot], a[j]
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                numerator = a[i][k] * a[j][j] - a[i][j] * a[j][k]
                quotient, remainder = divmod(numerator, prev)
                if remainder:
                    raise ArithmeticError("Nonexact Bareiss division")
                a[i][k] = quotient
        prev = a[j][j]
    return sign * a[-1][-1]


def verify(record):
    triples = {(3*i, 3*i+1, 3*i+2) for i in range(9)}
    for x, y, z in record["specification"]:
        for h in range(3):
            triples.add(tuple(sorted((3*x+h, 3*y+h, 3*z+(h+1)%3))))
    blocks = sorted(triples)
    rng = random.Random(460505)
    gcd, witnesses = 0, []
    for _ in range(2000):
        index = sorted(rng.sample(range(len(blocks)), 27))
        value = determinant([[int(i in blocks[j]) for j in index] for i in range(27)])
        new = math.gcd(gcd, value)
        if new != gcd:
            witnesses.append({"zero_based_sorted_block_indices": index, "determinant": value})
            gcd = new
        if gcd == 3:
            return witnesses
    raise ArithmeticError("No complete set of minors")


raw = Path(sys.argv[1]).read_bytes()
if hashlib.sha1(b"blob " + str(len(raw)).encode() + bytes([0]) + raw).hexdigest() != "5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce":
    raise ValueError("Incorrect catalogue")
data = json.loads(raw)["survivors"]
samples = [211,219,248,249,257,291,293,294,296,302,323]
print(json.dumps({str(i): verify(data[i]) for i in samples}, indent=2))
