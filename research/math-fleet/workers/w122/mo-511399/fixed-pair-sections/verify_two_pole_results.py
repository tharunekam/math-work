import gzip
import json
import sys
from fractions import Fraction
from math import isqrt

def read(path):
    return [json.loads(line) for line in gzip.open(path, "rt")]

names = sys.argv[1:3]
ledgers = {name: read(name) for name in names}
expected = {(name, i) for name, data in ledgers.items() for i, row in enumerate(data) if row["rankUpper"]}
seen = set()
counts = 0
for line in open(sys.argv[3]):
    name, i, result = json.loads(line)
    assert (name, i) in expected - seen
    seen.add((name, i))
    a, b, u, v = ledgers[name][i]["abcuv"]
    assert ledgers[name][i]["classes"] == [1, 1]
    assert all(isqrt(k)**2 != k for k in (u*v, a*b, a*b*u*v))
    normal = [Fraction(u+v+(a+b)*u*v, a*b), Fraction(-2, a*b), Fraction(-a-b, a*b)]
    assert result["sections"] == [[1, list(map(str, normal)), [2, 2]]]
    assert result["testCounts"] == {str(h): 5 for h in range(1, 12, 2)}
    counts += sum(result["testCounts"].values())
assert seen == expected and len(seen) == 15 and counts == 450
print("All 15 exceptional cases and 450 exact candidates verified.")
