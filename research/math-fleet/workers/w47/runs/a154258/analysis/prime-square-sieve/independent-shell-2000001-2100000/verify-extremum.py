"""Independent exhaustive verifier for the sharp shell distance, using only Python integer arithmetic."""
import json, math
from pathlib import Path
r=json.loads(Path(__file__).with_name("extremum.json").read_text())
m,c,n,D,p=(r[x] for x in ("m","center","n","distance","prime"))
def prime(x):
    return x>=2 and all(x%d for d in range(2,math.isqrt(x)+1))
assert c==m*m and n==c+r["shift"] and n<(m+1)**2 and prime(m) and prime(p)
F=[0,1]
while F[-1]<=n:
    F.append(F[-1]+F[-2])
shifts={}
for i in range(2,len(F)):
    for j in range(2,len(F)):
        b=F[i]+F[j]**2
        if b<=n-3 and (F[i]%2 or F[j]%2):
            shifts.setdefault(b,(i,j))
assert r["shift"] in shifts
expected={}
boundary={}
for b,(i,j) in sorted(shifts.items()):
    x=n-b
    if x%2==0 or x==c:
        continue
    if abs(x-c)<D:
        expected[x]=(i,j)
    elif abs(x-c)==D:
        boundary[x]=(i,j)
checked=set()
for x,i,j,d,k in r["closer"]:
    assert x not in checked and expected[x]==(i,j) and d*k==x and 1<d<x and 1<k<x
    checked.add(x)
assert checked==set(expected) and len(checked)==r["closer_composite_count"]
assert boundary=={x:(i,j) for x,i,j in r["equal"]} and p in boundary
print(f"root={m} input={n} closest eligible prime={p} distance={D} closer composites={len(checked)}: exact")
