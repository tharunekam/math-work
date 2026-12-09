"""Replay the prime-row examples and enumerate their finite residue choices."""
import json
from itertools import combinations
from math import isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def verify(entry):
    marks = list(map(int, entry["marked_sites"]))
    rows = list(map(int, entry["prime_rows"]))
    k = len(rows)
    K = k * (k + 1) // 2
    assert len(set(marks)) == len(marks) == K + 1
    assert min(marks) == 0
    assert all(prime(p) for p in rows)
    assert len(set(rows)) == k
    width = max(marks) + 1
    assert width == int(entry["interval_site_count"])
    assert all(p*q >= width for p,q in combinations(rows, 2))
    assert all(len({n % p for n in marks}) < p
               for p in range(2, K + 2) if prime(p))
    options = []
    for i,p in enumerate(rows):
        classes = {}
        for index,n in enumerate(marks):
            classes[n%p] = classes.get(n%p, 0) | (1 << index)
        for j,l in combinations(range(len(marks)), 2):
            tags = set(entry["tags"][j]) & set(entry["tags"][l])
            expected = any(tag[:-1] == str(i) for tag in tags)
            assert ((marks[j]-marks[l])%p == 0) == expected
        options.append([0] + list(classes.values()))
    found = []
    largest = [max(mask.bit_count() for mask in opts) for opts in options]
    def visit(i, union, masks):
        if union.bit_count() + sum(largest[i:]) < K:
            return
        if i == k:
            assert union.bit_count() == K
            found.append(masks)
            return
        for mask in options[i]:
            visit(i+1, union|mask, masks+(mask,))
    visit(0, 0, ())
    pure = []
    for choice in found:
        counts = [sum((mask >> j) & 1 for mask in choice) for j in range(len(marks))]
        if all(sum(bool(mask & (1<<j)) and counts[j] == 1
                   for j in range(len(marks))) == 1 for mask in choice):
            pure.append(choice)
    assert len(pure) == 2 and len(found) == 2*k
    degrees = [sum(sum(a != b for a,b in zip(choice, other)) == 1 for other in found)
               for choice in found]
    assert sorted(degrees) == [1]*(2*k-2) + [k,k]
    return {"colors":k, "choicePatterns":prod(map(len,options)), "siteCount":len(marks),
            "maximumCovered":K, "minimizingChoices":len(found),
            "allSingletonMinimizingChoices":len(pure)}

if __name__ == "__main__":
    bundle = json.loads((HERE/"prime-row-examples.json").read_text())
    for row, expected in zip(bundle["examples"],bundle["verified"],strict=True):
        result = verify(row)
        assert result == expected
        print(result)
