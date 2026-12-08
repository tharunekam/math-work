"""Prove completeness of all moduli with uniform prime occupancy coefficient above 1/18."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
import json


def determinant(a, b):
    return a[0]*b[1] - a[1]*b[0]


def minor_gcd_histogram():
    rows = [(1, 0), (0, 1)]
    while len(rows) < 24:
        previous, current = rows[-2:]
        rows.append((4*current[0]+previous[0], 4*current[1]+previous[1]))
    histogram = Counter()
    for start, *rest in combinations(rows, 4):
        differences = [(a-start[0], b-start[1]) for a,b in rest]
        minors = [determinant(a,b) for a,b in combinations(differences, 2)]
        histogram[gcd(*minors)] += 1
    assert 0 not in histogram and sum(histogram.values()) == 10626
    return histogram


def prime_divisors(n):
    factor, factors = 2, set()
    while factor*factor <= n:
        if n % factor == 0:
            factors.add(factor)
            while n % factor == 0:
                n //= factor
        factor += 1
    if n > 1:
        factors.add(n)
    return factors


@lru_cache(maxsize=None)
def periodic(d):
    values, pair = [], (0,1 % d)
    while not values or pair != (0,1 % d):
        values.append(pair[0])
        pair = pair[1], (pair[0]+pair[1]) % d
    span = lcm(len(values),3)
    ordinary, squares = [Counter() for _ in range(3)], [Counter() for _ in range(3)]
    for i in range(span):
        value = values[i % len(values)]
        ordinary[i % 3][value] += 1
        squares[i % 3][value*value % d] += 1
    counts = Counter()
    for i in range(3):
        for j in range(3):
            if i == 0 and j == 0:
                continue
            for a, count_a in ordinary[i].items():
                for b, count_b in squares[j].items():
                    counts[(a+b) % d] += count_a*count_b
    assert sum(counts.values()) == 8*(span//3)**2
    return {"d": d, "period": len(values), "joint": span, "maximum": max(counts.values()),
            "denominator": 2*span**2, "residues": sorted(k for k,v in counts.items() if v == max(counts.values()))}


def main():
    histogram = minor_gcd_histogram()
    primes = sorted(set.union(*(prime_divisors(n) for n in histogram)))
    prime_tables = [periodic(d) for d in primes]
    candidates = [r["d"] for r in prime_tables if 18*r["maximum"] > r["denominator"]]
    assert candidates == [2,3,5,7,11]
    above, stopped = [], []
    def explore(d, first):
        row = periodic(d)
        if 18*row["maximum"] <= row["denominator"]:
            stopped.append(row)
            return
        above.append(row)
        for j in range(first,len(candidates)):
            explore(d*candidates[j],j)
    explore(1,0)
    assert sorted(r["d"] for r in above) == list(range(1,10))+[11,12]
    assert periodic(21)["maximum"]*18 == periodic(21)["denominator"]
    print(json.dumps({"choices":sum(histogram.values()),"minor_histogram":histogram,
                      "exceptional_primes":primes,"prime_tables":prime_tables,
                      "above_one_eighteenth":above,"stopped":stopped,"boundary_witness":periodic(21)},indent=2))


if __name__ == "__main__":
    main()
