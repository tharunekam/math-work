#!/usr/bin/env python3
"""Exact small-halfwidth comparisons at the minimal disjoint center."""
import hashlib
import json
import math
from pathlib import Path

def oddpart(t):
    return t//(t & -t)

rows=[]
for h in range(1,8):
    defect=oddpart(math.factorial(h-1))
    upper=oddpart(math.lcm(*range(1,3*h+1)))
    lower=(3*h)**h
    assert lower>=defect*upper
    rows.append(dict(h=h,product_strictly_greater_than=lower,odd_factorial=defect,odd_lcm=upper))
print(json.dumps(dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),all_passed=True,rows=rows),indent=2))
