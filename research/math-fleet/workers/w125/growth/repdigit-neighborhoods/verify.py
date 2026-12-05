"""Check both triangular identities and decimal digit differences in every recorded row."""
import json
from pathlib import Path
from math import isqrt

rows=json.loads(Path(__file__).with_name("hits.json").read_text())["witnesses"]
seen=set()
for row in rows:
    n, triangle, j, transformed = (int(row[k]) for k in ("input_index","triangle","output_index","difference"))
    assert n>75_000_000_000 and n not in seen
    seen.add(n)
    assert triangle==n*(n+1)//2
    digits=str(triangle)
    gaps=[abs(int(a)-int(b)) for a,b in zip(digits,digits[1:])]
    assert int("".join(map(str,gaps)) or "0")==transformed
    assert j*(j+1)//2==transformed
    assert isqrt(8*transformed+1)==2*j+1 and (2*j+1)**2==8*transformed+1
    R=int(str(row["repdigit"])*row["repdigit_length"])
    center=(isqrt(8*R+1)-1)//2
    assert center==int(row["center_index"])
    assert int(row["window"][0])<=n<=int(row["window"][1])
print("PASS:",len(rows),"exact triangular pairs.")
