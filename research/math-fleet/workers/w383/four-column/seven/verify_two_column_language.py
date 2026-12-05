"""Check the two-column extension criterion and transfer-matrix orbit counts."""
from itertools import product
from math import gcd
import json
M=((2,1,0),(0,1,1),(2,0,0))
def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
trace=[3]
power=[[int(i==j) for j in range(3)] for i in range(3)]
for n in range(1,43):
    power=matmul(power,M)
    trace.append(sum(power[i][i] for i in range(3)))
records=[]
for p in range(1,10):
    mask=(1<<p)-1
    rot=lambda w:(w>>1)|((w&1)<<(p-1))
    count=0
    for a,b in product(range(mask+1),repeat=2):
        q=a^rot(b)
        if b & ~q: continue
        base=q&~b
        cfree=b
        feasible=False
        while True:
            c=base|cfree
            if not (c & ~(b^rot(c))):
                feasible=True
                break
            if cfree==0:break
            cfree=(cfree-1)&b
        # At a 0 in b, the next column's bit is uniquely fixed to q.
        # B records b=1, Y records b=0 and c=1, X records b=0 and c=0.
        code=''.join('B' if b>>t&1 else 'Y' if q>>t&1 else 'X' for t in range(p))
        doubled=code*3
        test=not ('YX' in doubled or 'YBY' in doubled)
        assert test==feasible,(p,a,b,code)
        count+=test
    assert count==trace[p]
    records.append({"period":p,"labeled":count})
neck={p:sum(trace[gcd(p,r)] for r in range(p))//p for p in (7,14,21,28)}
print(json.dumps({"finite_exhaustion":records,"rotation_classes":neck},indent=2))
