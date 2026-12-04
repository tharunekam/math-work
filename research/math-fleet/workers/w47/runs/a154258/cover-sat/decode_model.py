"""Turn a SAT assignment into two exact candidate checks and factor certificates."""
from argparse import ArgumentParser
from math import prod
from pathlib import Path
import json

from cover import FAMILIES, shifts_for


def decode(name, output):
    parity, _, primes = FAMILIES[name]
    modulus = 2*prod(primes)
    shifts = shifts_for(parity,2*modulus-4)
    lines = output.splitlines()
    assert 's SATISFIABLE' in lines
    positives={int(x) for row in lines if row.startswith('v ') for x in row.split()[1:] if int(x)>0}
    residues = {}
    pos = 0
    for p in primes:
        observed = sorted({u%p for u in shifts})
        selected=[r for k,r in enumerate(observed, start=pos+1) if k in positives]
        assert len(selected)<=1
        residues[p] = selected[0] if selected else 0
        pos += 2*len(observed)  # one literal and one prefix flag per observed class
    assert all(any(u%p==residues[p] for p in primes) for u in shifts)
    r = (parity * (modulus//2) + sum(a*(modulus//p)*pow(modulus//p,-1,p)
                                      for p,a in residues.items())) % modulus
    assert r%2 == parity and all(r%p == a for p,a in residues.items())
    outcomes=[]
    for n in (r,r+modulus):
        if n<5:
            continue
        factors = []
        exceptions = []
        for u in shifts:
            if u>n-3:
                break
            diff=n-u
            q=next(p for p in primes if diff%p==0)
            if diff==q:
                exceptions.append(dict(shift=u,prime=q))
            else:
                assert 1<q<diff
                factors.append([u,q])
        result=dict(n=n,prime_exceptions=exceptions,eligible_shifts=len(factors)+len(exceptions))
        if not exceptions:
            result.update(status="counterexample_candidate_requires_Lean",proper_divisors=factors)
        else:
            result['status']="represented_by_prime_exception"
        outcomes.append(result)
    return dict(family=name,modulus=modulus,residues=residues,outcomes=outcomes)

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('family',choices=FAMILIES)
    ap.add_argument('solver_output',type=Path)
    args=ap.parse_args()
    print(json.dumps(decode(args.family,args.solver_output.read_text()),indent=2))
