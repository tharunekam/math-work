"""Exact determinant divisors for a finite integer moment graph in Newton coordinates."""
from itertools import combinations
from math import factorial, gcd, prod
import json


def determinant_divisor(row, degree):
    baseline = prod(factorial(j) for j in range(1, degree + 1))
    divisor = 0
    changes = []
    inspected = 0
    for sites in combinations(row, degree + 1):
        determinant = prod(b-a for a,b in combinations(sites, 2))
        assert determinant % baseline == 0
        normalized = determinant // baseline
        reduced = gcd(divisor, normalized)
        inspected += 1
        if reduced != divisor:
            changes.append([list(sites), str(reduced)])
            divisor = reduced
        if divisor == 1:
            break
    return dict(degree=degree, normalized_index=str(divisor),
                monomial_index=str(divisor * baseline), minors_inspected=inspected,
                running_gcd_witnesses=changes)


def audit(row):
    assert row == sorted(set(row))
    triples = {a+b+c for i,a in enumerate(row)
               for j,b in enumerate(row[:i+1]) for c in row[:j+1]}
    assert len(triples) == len(row)*(len(row)+1)*(len(row)+2)//6
    return dict(row=row, results=[determinant_divisor(row,d) for d in range(1, 8)])


if __name__ == "__main__":
    rank16 = [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714]
    rank20 = [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
    print(json.dumps([audit(rank16), audit(rank20)], indent=2))
