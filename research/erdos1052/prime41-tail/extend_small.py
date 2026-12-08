"""Find additional small-prime half-exponent obstructions via the two integer factors."""
import json,time
from pathlib import Path
from sympy import factorint, isprime, primerange
p=Path(__file__).parent
rows=json.loads((p/'exponent_rows.json').read_text())
keys={k for k,c in rows}|{3,5,7}
core={2,3,5,7,13,41,127,163,1303,3301,3361,8191}
occupied={3:5,7:13,13:3301,127:3301,163:1303}
def obstruction(q,depth):
    if q in core or not isprime(q):return None
    if q<=18128:return [q]
    if depth==0:return None
    for child in factorint(q+1,limit=10000):
        if child in core:continue
        ans=obstruction(int(child),depth-1)
        if ans:return [q]+ans
    return None
results=[]
for r in primerange(3,800):
    if r in keys or r%8 not in (1,3):continue
    x=2**((r-1)//2)
    for f in (x*x+(x-1)**2,x*x+(x+1)**2):
        found=False
        for q in factorint(f,limit=30000):
            ans=obstruction(int(q),4)
            if ans:
                results.append([r,ans]);print(r,ans,flush=True);found=True;break
        if found:break
    (p/'extended_rows.json').write_text(json.dumps(results)+'\n')
