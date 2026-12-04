"""Check both the cardinality inequality and the cross-strip count on finite cyclic sets."""
from itertools import combinations
import json


def verify():
    sets = 0
    cases = 0
    for modulus in range(2, 14):
        for bits in range(1 << (modulus-1)):
            marks = {0} | {i+1 for i in range(modulus-1) if bits >> i & 1}
            diffs = {(x-y) % modulus for x in marks for y in marks if x != y}
            if len(diffs) != len(marks)*(len(marks)-1):
                continue
            sets += 1
            counts = {length: [sum((t+i) % modulus in marks for i in range(length))
                               for t in range(modulus)] for length in range(modulus+1)}
            for length in range(modulus+1):
                for r in range(min(length, modulus-length)+1):
                    maximum = max(counts[length])
                    products = [counts[r][t] * counts[r][(t+length) % modulus] for t in range(modulus)]
                    assert sum(products) <= r*r
                    assert all(c <= maximum+p for c, p in zip(counts[length+r], products))
                    assert len(marks)*(length+r) <= modulus*maximum+r*r
                    cases += 1
    return sets, cases


sets, cases = verify()
marks7 = [17,22,34,36,37,43,47]
examples = {}
for length in (40,41):
    windows = [[i for i in range(1,length+1) if (t+i)%48 in marks7] for t in range(48)]
    chosen = max(windows,key=len)
    assert len(chosen) == 7 and len({b-a for a,b in combinations(chosen,2)}) == 21
    examples[length] = chosen
print(json.dumps(dict(normalized_sidon_sets=sets, length_and_strip_cases=cases,
                      genuine_seven_mark_windows=examples), indent=2))
