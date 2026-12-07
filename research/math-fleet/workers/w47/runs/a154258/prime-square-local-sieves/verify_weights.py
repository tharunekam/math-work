"""Independently evaluate the exact local weights by Mobius inclusion-exclusion."""
from collections import Counter
from math import gcd, prod
from pathlib import Path
import json
import sys

def verify(record):
    primes=record["primes"]
    modulus=prod(primes)
    fib=[]
    a,b=0,1
    while not fib or (a,b)!=(0,1):
        fib.append(a)
        a,b=b,(a+b)%modulus
    assert len(fib)==record["L"]
    tests={a:record["min"][parity] for parity,row in enumerate(record["min_example"]) for a in row}
    tests.update({a:record["max"][parity] for parity,row in enumerate(record["max_example"]) for a in row})
    values=dict.fromkeys(tests,0)
    divisors=[(1,1)]
    for p in primes:
        divisors += [(p*d,-sign) for d,sign in divisors]
    for d,sign in divisors:
        linear=Counter(f%d for f in fib)
        square=Counter(f*f%d for f in fib)
        even_linear=Counter(f%d for f in fib[::3])
        even_square=Counter(f*f%d for f in fib[::3])
        for a in values:
            value=sum(count*square[(a-x)%d] for x,count in linear.items())
            value-=sum(count*even_square[(a-x)%d] for x,count in even_linear.items())
            values[a]+=sign*value
    assert values==tests,(values,tests)
    assert record["total"]==record["eligible_pairs"]*prod(p-1 for p in primes)
    return {"M":modulus,"L":len(fib),"tested_extremal_classes":len(values),
            "checksum":sum((a+1)*w for a,w in values.items())}

if __name__=="__main__":
    records=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps([verify(record) for record in records],indent=2))
