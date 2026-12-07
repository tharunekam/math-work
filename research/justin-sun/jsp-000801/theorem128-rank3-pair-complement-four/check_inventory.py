#!/usr/bin/env python3
"""Independent inverse-lift inventory and saved source/output hash checker."""
from itertools import product
from math import gcd
from pathlib import Path
from hashlib import sha256
import json

FAMILIES = {'1113': (1,1,1,3,3851), '1122': (1,1,2,2,3968),
            '1133': (1,1,3,3,4591), '1223': (1,2,2,3,4777),
            '1333': (1,3,3,3,5063), '2233': (3,2,2,3,5304)}

def inventory(a,b,c,d):
    # Start with primitive quotient directions, not with original short rows.
    coeffs = (b,c,d)
    caps = tuple(3*(a+x) for x in coeffs)
    for t in range(1,12*a+1):
        for u in product(*(range(-cap,cap+1) for cap in caps)):
            if u > tuple(-v for v in u) or (t+sum(u))%2 or gcd(t,*u)!=1:
                continue
            lim=min([12*a//t]+[cap//abs(v) for cap,v in zip(caps,u) if v])
            for k in range(a//gcd(a,t),lim+1,a//gcd(a,t)):
                # Inverse equation: a*x_i = k*u_i + c_i*x_2.
                if any(all((k*v+w*x)%a==0 and abs(k*v+w*x)<=3*a
                           for v,w in zip(u,coeffs)) for x in range(-3,4)):
                    yield (t,*u)
                    break

def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()

def verify(family):
    a,b,c,d,count=FAMILIES[family]
    expected=set(inventory(a,b,c,d)); assert len(expected)==count
    actual=set()
    receipt=json.loads(Path(f'RECEIPT-{family}.json').read_text())
    counts=[0]*6
    for row in receipt['shards']:
        shard=row['shard']; path=Path(f'cases/{family}-{shard}.tsv')
        hashes=row['hashes']
        for source in ('producer.cpp','verifier.cpp','compare.py'):
            assert digest(source)==hashes[source]
        assert digest(path)==hashes['producer.tsv'], (family,shard,'hash')
        tally=[0]*6
        for line in path.read_text().splitlines():
            fields=line.split(maxsplit=4)
            key=tuple(map(int,fields[:4])); assert key not in actual
            actual.add(key); tally[0]+=1
            v=fields[4]
            i=1 if v=='degenerate' else 2 if v=='covered' else 3 if 'graph=excluded' in v else 4 if 'hit=0' in v else 5 if 'hit=1' in v else None
            assert i is not None
            tally[i]+=1
        assert tally==row['counts']
        counts=[x+y for x,y in zip(counts,tally)]
    assert actual==expected, (len(actual),len(expected),sorted(actual^expected)[:10])
    assert counts==receipt['counts']
    print(f'{family}: {len(expected)} exact inventory and hash agreement; counts {counts}')
    return counts

if __name__=='__main__':
    aggregate=[0]*6
    for family in FAMILIES:
        aggregate=[x+y for x,y in zip(aggregate,verify(family))]
    assert aggregate==[27554,424,190,26894,46,0]
    print('aggregate',aggregate)
