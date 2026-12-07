#!/usr/bin/env python3
import json
import math
import sys
from functools import lru_cache
from pathlib import Path
from sympy import factorint

@lru_cache(None)
def kernel(n):
    result = 1
    for p, exponent in factorint(n).items():
        if exponent % 2:
            result *= int(p)
    return result

source = Path(sys.argv[1])
output = Path(sys.argv[2])
class_file = Path(sys.argv[3])
classes = {}
count = 0
largest = 0
with source.open() as src, output.open("w") as out:
    for line in src:
        values = list(map(int, line.split()))
        a, b, g = values[:3]
        heights, multipliers = values[3::2], values[4::2]
        assert len(heights) == 6
        out.write(str(count))
        for h, d in zip(heights, multipliers):
            assert h % g == 0
            x = h // g
            s = kernel(x)
            common = math.gcd(s, d)
            squareclass = s * d // (common * common)
            key = f"{x},{d}"
            if key in classes:
                assert classes[key] == str(squareclass)
            classes[key] = str(squareclass)
            largest = max(largest, x)
            assert x < 2**53 and d < 2**53
            out.write(f" {x} {d} {squareclass}")
        out.write("\n")
        count += 1
class_file.write_text(json.dumps(classes, sort_keys=True, separators=(",", ":")) + "\n")
print(json.dumps({"rows": count, "distinct_pairs": len(classes),
                  "largest_height": largest, "factorizations": kernel.cache_info().misses}), flush=True)
