"""Verify the stored Möbius factor and Lucas primality certificates without an external factorizer."""
import argparse
from collections import Counter
from functools import cache
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SMALL = 200000


def lucas_witness(q, p):
    for a in range(2,257):
        if pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//p,q)-1,q)==1:
            return a
    raise ValueError((q,p))


def generate(roots):
    sys.dont_write_bytecode = True
    sys.path.insert(0,str(HERE.parents[1]/'colliders'))
    from check import factor_batch
    nodes = {}
    todo = {q for q in roots if q>SMALL}
    while todo:
        missing = set()
        for n, factors in factor_batch(sorted(q-1 for q in todo)):
            q = n+1
            nodes[q] = [{'prime':p,'exponent':e,'base':lucas_witness(q,p)}
                        for p,e in sorted(Counter(factors).items())]
            missing.update(p for p in factors if p>SMALL)
        todo = missing-set(nodes)
    return {str(q):nodes[q] for q in sorted(nodes)}


def verify_replay(data,nodes):
    used = set()

    @cache
    def prime(q):
        assert q>1
        if q <= SMALL:
            assert all(q%d for d in range(2,isqrt(q)+1)), q
            return
        used.add(q)
        parts = nodes[str(q)]
        ps = [row['prime'] for row in parts]
        assert ps==sorted(set(ps)) and parts
        assert prod(row['prime']**row['exponent'] for row in parts)==q-1
        for row in parts:
            p,e,a = row['prime'],row['exponent'],row['base']
            assert 2<=p<q and e>0
            prime(p)
            assert pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//p,q)-1,q)==1

    assert data['g']==5040 and data['maximum_rank']==503 and data['strict_prime_threshold']==2200
    indices = [k for k in range(1,504) if 5040%k==0]
    assert [b['index'] for b in data['components']]==data['eligible_indices']==indices
    fib = [0,1]
    for _ in range(2,max(indices)+1):
        fib.append(fib[-1]+fib[-2])
    roots = set()
    components = {}
    for row in data['components']:
        d = row['index']
        fs = {int(p):e for p,e in row['factorization'].items()}
        for p,e in fs.items():
            assert e>0
            prime(p)
        roots.update(fs)
        component = prod(p**e for p,e in fs.items())
        assert component == row['mobius_component']
        components[d] = component
        assert prod(c for e,c in components.items() if d%e==0) == fib[d]
    assert {int(q) for q in nodes}==used
    assert [row['prime'] for row in data['candidates']]==[q for q in sorted(roots) if q>2200]
    for r in data['candidates']:
        q,z,T = r['prime'],r['rank'],r['period']
        assert 10080%T==0 and 5040%z==0 and z<=503 and T%z==0
        assert r['period_quotient']*T==10080
        x,y = 0,1
        for n in range(1,T+1):
            x,y = y,(x+y)%q
            assert ((x,y)==(0,1)) == (n==T)
            assert (x==0)==(n%z==0)
        assert [d for d in indices if not fib[d]%q]==r['indices_divisible']==[d for d in indices if d%z==0]
    return {'components':len(components),'distinct_prime_factors':len(roots),'lucas_nodes':len(used),
            'candidate_primes':len(data['candidates']),'rank_period_pairs':len({(r['rank'],r['period']) for r in data['candidates']})}


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    args = parser.parse_args()
    data = json.loads((HERE/'candidates.json').read_text())
    target = HERE/'lucas-certificate.json'
    if args.generate:
        roots = {int(p) for row in data['components'] for p in row['factorization']}
        target.write_text(json.dumps(generate(roots),indent=2)+'\n')
    print(json.dumps(verify_replay(data,json.loads(target.read_text())),indent=2))
