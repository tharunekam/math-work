"""Independently replay single-index certificates with Python integers and Lucas induction."""
from collections import Counter
from functools import cache
from math import gcd,isqrt,prod
from pathlib import Path
import hashlib,json
base=Path(__file__).resolve().parent
bad={23,41,53,97}
rows=json.loads((base/'witnesses.json').read_text())
cert={int(k):v for k,v in json.loads((base/'lucas.json').read_text()).items()}
@cache
def prime(n):
    if n==2:return
    assert n>2
    state=cert[n]
    a,pf=state['g'],state['factors']
    assert pf and prod(pf)==n-1
    assert pow(a,n-1,n)==1
    for p in set(pf):
        assert 1<p<n and pow(a,(n-1)//p,n)!=1
        prime(p)
def edge(d,available,s,q):
    assert s in available
    if s==2: assert pow(4,d,q)==q-1
    else: assert s not in bad and (s+1)%q==0
expected=[r for r in range(131,4097,8) if all(r%t for t in range(2,isqrt(r)+1))]
done=[]
for row in rows:
    r=row['r'];assert r in expected and r not in done
    if 'F' in row:
        F=row['F']
        assert pow(4,r,F)==F-1 and F%3==2 and gcd(F,2*5*prod(bad))==1
    else:
        sset={2}
        for s,q in row['path']:
            assert q!=2;prime(q);edge(r,sset,s,q);sset.add(q)
        q,*ds=row['terminal']
        assert q>2 and q not in bad and len(set(ds))==len(ds) and len(ds) in (1,2)
        prime(q)
        for s in ds:edge(r,sset,s,q**(3-len(ds)))
    done.append(r)
print(json.dumps({'verified_rows':len(done),'composite_witness_rows':sum('F' in w for w in rows),'successor_witness_rows':sum('path' in w for w in rows),'uncovered':sorted(set(expected)-set(done)),'primality_nodes':prime.cache_info().currsize,'witnesses_sha256':hashlib.sha256((base/'witnesses.json').read_bytes()).hexdigest(),'lucas_sha256':hashlib.sha256((base/'lucas.json').read_bytes()).hexdigest()},indent=2))
