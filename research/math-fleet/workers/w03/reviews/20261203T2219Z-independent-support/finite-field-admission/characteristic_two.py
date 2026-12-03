"""Small GF(2) admission census for MathOverflow 230767. Standard Python only."""
import hashlib
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path


def primitive_power_table(d):
    """Find a binary polynomial for which successive powers of T visit all nonzero residues."""
    size = 1 << d
    for modulus in range(size + 1, 2 * size, 2):
        x = 1
        powers = []
        seen = set()
        while x and x not in seen:
            seen.add(x)
            powers.append(x)
            x <<= 1
            if x & size:
                x ^= modulus
        if x == 1 and len(powers) == size - 1:
            # Every nonzero residue has an inverse (another power of T), so this is a field.
            return modulus, powers
    raise ValueError("No primitive defining polynomial found")


def gaussian(d, n):
    numerator = denominator = 1
    for i in range(n):
        numerator *= (1 << d) - (1 << i)
        denominator *= (1 << n) - (1 << i)
    return numerator // denominator


def normalized_bases(d, n):
    """Unique RREF basis, least-significant pivot first. The first row is 1."""
    for pivots in combinations(range(1, d), n - 1):
        free_columns = [j for j in range(1, d) if j not in pivots]
        row_lists = []
        for p in pivots:
            rows = [1 << p]
            for j in free_columns:
                if j > p:
                    rows += [w ^ (1 << j) for w in rows]
            row_lists.append(rows)
        for rows in product(*row_lists):
            yield (1,) + rows


def independent(blocks, d):
    pivots = [0] * d
    for x in blocks:
        while x:
            c = x.bit_length() - 1
            if not pivots[c]:
                pivots[c] = x
                break
            x ^= pivots[c]
        else:
            return False
    return True


def span(basis):
    rows = [0]
    for b in basis:
        rows += [v ^ b for v in rows]
    return sorted(rows)


def census(d, n):
    m = d // n
    assert n * m == d
    modulus, powers = primitive_power_table(d)
    logs = {x: i for i, x in enumerate(powers)}
    order = (1 << d) - 1
    generators = [j for j in range(1, order) if gcd(j, order) == 1]
    subfield = sorted([0] + powers[::order // ((1 << n) - 1)])
    # Multiplication by theta^i adds i * log(theta) in the nonzero power table.
    offsets = [[(i * e) % order for i in range(m)] for e in generators]
    double_powers = powers + powers
    total = passed = checks = 0
    failed_at = {}
    exceptions = []
    normal_survivors = []
    for basis in normalized_bases(d, n):
        total += 1
        exponents = [logs[b] for b in basis]
        for index, shifts in enumerate(offsets):
            checks += 1
            if not independent((double_powers[w + t] for t in shifts for w in exponents), d):
                failed_at[index + 1] = failed_at.get(index + 1, 0) + 1
                break
        else:
            passed += 1
            ws = span(basis)
            normal_survivors.append(list(basis))
            if ws != subfield:
                exceptions.append({"basis": list(basis), "span": ws, "subfield": subfield})
    expected = gaussian(d - 1, n - 1)
    assert total == expected
    assert total == passed + sum(failed_at.values())
    assert any(span(b) == subfield for b in normal_survivors)
    return {"d": d, "n": n, "m": m, "primitive_modulus_bits": hex(modulus),
            "primitive_elements": len(generators), "normalized_subspaces": total,
            "passed_every_primitive": passed, "successful_bases": normal_survivors,
            "non_subfield_survivors": exceptions, "rank_tests": checks,
            "first_failing_primitive_index_histogram": failed_at}


if __name__ == "__main__":
    cases = [(4, 2), (6, 2), (6, 3), (8, 2), (8, 4), (9, 3), (10, 2), (12, 2)]
    results = []
    for d, n in cases:
        row = census(d, n)
        results.append(row)
        print(d, n, row["normalized_subspaces"], row["passed_every_primitive"],
              row["non_subfield_survivors"], flush=True)
    source = Path(__file__)
    output = {"scope": "Only R=GF(2), one normalized subspace per distinct subspace containing 1, no claim for untested fields",
              "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(), "cases": results}
    source.with_name("characteristic_two_results.json").write_text(json.dumps(output, indent=2) + "\n")
