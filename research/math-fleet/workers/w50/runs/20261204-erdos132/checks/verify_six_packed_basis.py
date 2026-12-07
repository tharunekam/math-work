"""Check homogeneous six-colour Gram certificates at a degree-specific integer point.

The mixed determinant has coefficient l1 norm at most 6*3^3. Each residual
coefficient has absolute value less than the chosen digit base. Fixed-degree
monomials have distinct exponent sums for the recorded B_h weights.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import file_digest, sha256
from itertools import combinations_with_replacement
from math import comb, prod
from pathlib import Path
import gzip
import json
import sys
import time


WEIGHTS = {
    3: (0, 2, 11, 26, 42, 45),
    4: (0, 1, 17, 70, 95, 100),
    5: (0, 2, 63, 171, 190, 200),
}
BANKS = {
    5: ("d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a", 5,
        "c9c894a75ff5145ac59f236a888f8111930c1fa4af7459e582994fae99f025a8"),
    6: ("64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab", 395868,
        "8974aebcc2bb50c60ed6b2a0aa4e7d6e300343f2dba4652ae0e2f3ff26062bc1"),
    7: ("c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3", 10034,
        "714502c04f6d9bf46ffda6fe90b3e020e3d9c0f80e6243eb73bf88ad757efd1c"),
}


def weight_audit():
    counts = {}
    for degree, weights in WEIGHTS.items():
        sums = [sum(choice) for choice in combinations_with_replacement(weights, degree)]
        assert len(sums) == len(set(sums)) == comb(degree + 5, 5)
        counts[degree] = dict(monomials=len(sums), max_exponent=max(sums))
    return counts


def determinant(base, rows, columns, table):
    entries = [[table[base][i] + table[base][j] - table[i][j] for j in columns] for i in rows]
    (a, b, c), (d, e, f), (g, h, i) = entries
    return a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)


def verify(record, n):
    pattern, factors, terms = record["pattern"], record["product"], record["terms"]
    assert len(pattern) == n*(n-1)//2 and set(pattern) == set(range(6))
    degree = sum(power for _, power in factors)
    weights = WEIGHTS[degree]
    scale = record["scale"]
    assert type(scale) is int and scale != 0
    for labels, power in factors:
        assert len(labels) in (1,2) and len(set(labels)) == len(labels)
        assert all(type(i) is int and 0 <= i < 6 for i in labels) and type(power) is int and power > 0
    left_mass = abs(scale) * prod(len(labels) ** power for labels,power in factors)
    multiplier_mass = sum(abs(c) for _, _, _, multiplier in terms for c, _ in multiplier)
    bound = left_mass + 162 * multiplier_mass
    digit_bits = bound.bit_length()
    assert bound < 1 << digit_bits
    values = [1 << (digit_bits * exponent) for exponent in weights]
    left = scale
    for labels, power in factors:
        factor = values[labels[0]]
        if len(labels) == 2:
            factor -= values[labels[1]]
        left *= factor ** power

    table = [[0]*n for _ in range(n)]
    edge = iter(pattern)
    for i in range(n):
        for j in range(i+1,n):
            table[i][j] = table[j][i] = values[next(edge)]
    right = 0
    for base, rows, columns, multiplier in terms:
        assert 0 <= base < n and len(rows) == len(columns) == 3
        assert len(set([base,*rows])) == len(set([base,*columns])) == 4
        assert all(0 <= i < n for i in [*rows,*columns])
        value = 0
        for coefficient, powers in multiplier:
            assert type(coefficient) is int and len(powers) == 6
            assert all(type(power) is int and power >= 0 for power in powers)
            assert sum(powers) + 3 == degree
            shift = sum(power * exponent for power,exponent in zip(powers,weights))
            value += coefficient << (digit_bits * shift)
        right += value * determinant(base, rows, columns, table)
    if left != right:
        raise ValueError("Nonzero packed residual")
    return degree, digit_bits, abs(left).bit_length()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bank", type=Path)
    parser.add_argument("sites", type=int, choices=BANKS)
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    expected_sha, expected_count, expected_selected = BANKS[options.sites]
    with options.bank.open("rb") as bank:
        assert file_digest(bank, "sha256").hexdigest() == expected_sha
    index = weight_audit()
    selected = sha256()
    degrees = Counter()
    max_bits = max_value = 0
    count = 0
    start = time.monotonic()
    opener = gzip.open if options.bank.suffix == ".gz" else open
    with opener(options.bank, "rb") as bank:
        for num, line in enumerate(bank, 1):
            record = json.loads(line)
            if record["n"] != options.sites or max(record["pattern"]) + 1 != 6:
                continue
            try:
                degree, bits, value_bits = verify(record, options.sites)
            except Exception as problem:
                raise RuntimeError(f"Source line {num}, selected interval {count}") from problem
            degrees[degree] += 1
            max_bits, max_value = max(max_bits,bits), max(max_value,value_bits)
            selected.update(line)
            count += 1
            if count % 10000 == 0:
                print(f"{count} checked",file=sys.stderr,flush=True)
    assert count == expected_count and selected.hexdigest() == expected_selected
    with Path(__file__).open("rb") as driver:
        driver_sha = file_digest(driver, "sha256").hexdigest()
    receipt = dict(source="Amit and Claude, planar-distance-sets, g7-certificates-v1",
                   sites=options.sites, colours=6, rows=count, degree_histogram=dict(sorted(degrees.items())),
                   bank_sha256=expected_sha, selected_lines_sha256=expected_selected, python_sha256=driver_sha,
                   exponent_weights=WEIGHTS, exponent_injectivity=index, max_digit_bits=max_bits,
                   max_product_value_bits=max_value, elapsed_seconds=round(time.monotonic()-start, 3),
                   method="Exact one-point evaluation with collision-free homogeneous monomial exponents and a strict coefficient-mass bound",
                   passed=True, lean_kernel_receipt=False)
    options.output.write_text(json.dumps(receipt,indent=2) + "\n")
    print(json.dumps(receipt,indent=2))


if __name__ == "__main__":
    main()
