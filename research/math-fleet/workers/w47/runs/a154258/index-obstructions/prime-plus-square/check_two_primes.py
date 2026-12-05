from functools import reduce
from math import gcd
from pathlib import Path
import json

def odd_part(v):
    while v and v%2==0: v//=2
    return v

fib=[0,1]
for j in range(40): fib.append(fib[-2]+fib[-1])
for record in json.loads(Path(__file__).with_name("two-prime-obstruction.json").read_text()):
    rows=[(t,int(x)) for t,x in record["rows"]]
    assert all(2<=t and fib[t]**2==x and (x+1)%2==record["e"] for t,x in rows)
    possible=[]
    for mask in range(1,2**len(rows),2):
        groups=[[x for j,(_,x) in enumerate(rows) if (mask>>j)&1==b] for b in (0,1)]
        divisors=[odd_part(reduce(gcd,(v-g[0] for v in g),0)) for g in groups]
        if 1 not in divisors: possible.append([mask,[str(x) for x in divisors]])
    assert possible==record["checks"]
    for mask,ds in possible:
        for n in map(int,ds):
            assert n>1
            while n%3==0: n//=3
            assert n==1
    print("parity",record["e"],"checked",2**(len(rows)-1),"partitions; odd prime 3 forced in both groups")
