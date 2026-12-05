"""Verify all positive witnesses and all claimed finite failures for the fixed-wheel certificates."""
from argparse import ArgumentParser
from itertools import combinations
from math import gcd
from pathlib import Path
import json

def verify(cert,small):
    d=json.loads(cert.read_text());a=json.loads(small.read_text())
    k=d['k'];assert k==a['k']
    H=max(max(f) for f in d['families'])+2
    fib=[0,1]
    while fib[-1]<=H:fib.append(fib[-1]+fib[-2])
    failures=set(a['exceptional_inputs'])
    witnesses={int(n):v for n,v in a['witnesses'].items()}
    assert not failures.intersection(witnesses)
    assert failures.union(witnesses)==set(range(5,H+1))
    select=lambda rs:all(gcd(x,y)==1 for x,y in combinations(rs,2))
    for n in failures:
        rs={n-u-v*v for u in fib[2:] for v in fib[2:] if (u%2 or v%2) and n-u-v*v>=3 and (n-u-v*v)%2}
        assert all(not select(c) for c in combinations(rs,k))
    for n,rows in witnesses.items():
        assert len(rows)==k and all(min(s,t)>=2 and (fib[s]%2 or fib[t]%2) for s,t in rows)
        rs=[n-fib[s]-fib[t]**2 for s,t in rows]
        assert all(p>=3 and p%2 for p in rs) and len(set(rs))==k and select(rs)
    assert max(failures)==a['largest_failure']
    print(k,'pairwise coprime residuals: exact threshold',max(failures)+1)
if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('certificate',type=Path);a.add_argument('prefix',type=Path)
    a=a.parse_args();verify(a.certificate,a.prefix)
