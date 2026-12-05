"""Construct and independently check prime-successor certificates for the repeated prime 53."""
from collections import deque, defaultdict
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
import hashlib
import json

import sympy

ROOT = Path(__file__).resolve().parent
PRIOR = {12:6279254532097, 13:497221633, 14:65537, 15:2752513, 16:983826433, 17:786433, 22:469762049}
ROWS = PRIOR | {r['k']:r['seed_prime'] for r in json.loads((ROOT/'receipts.json').read_bytes())['rows']}


def candidates(seed):
    # All arcs go to smaller odd primes. Each vertex needs only one path
    # from the seed, but every possible supplier of a square must be retained.
    paths = {seed: [seed]}
    supplies = defaultdict(list)
    todo = deque([seed])
    answers = []
    while todo:
        p = todo.popleft()
        for r, m in sympy.factorint(p+1).items():
            r = int(r)
            if r in (2, 53):
                continue
            if r not in paths:
                paths[r] = paths[p] + [r]
                todo.append(r)
            if m > 1:
                answers.append(([paths[p]],r))
            supplies[r].append(p)
    for r, parents in supplies.items():
        for a,b in combinations(parents, 2):
            answers.append(([paths[a],paths[b]],r))
    def cost(candidate):
        ps, r = candidate
        used = set().union(*ps) - {seed}
        return (sum(p > 2_000_000 for p in used),len(used),len(ps),sum(p.bit_length() for p in used),r)
    return min(answers,key=cost)


def factors(n):
    return [[int(p),int(e)] for p,e in sorted(sympy.factorint(n).items())]


def main():
    rows = []
    prs = set()
    for k,q in sorted(ROWS.items()):
        paths, r = candidates(q)
        members = set().union(*paths) | {r}
        prs.update(members)
        assert pow(53,2**k,q) == q-1
        for path in paths:
            assert path[0] == q
            for a,b in zip(path,path[1:]):
                assert b < a and (a+1) % b == 0
        assert not members & {2,53}
        sinks = [p[-1] for p in paths]
        assert len(sinks) == len(set(sinks)) in (1,2)
        if len(sinks)==1:
            assert (sinks[0]+1) % r**2 == 0
        else:
            assert all((s+1)%r==0 for s in sinks)
        rows.append(dict(level=k,seed=q,paths=paths,square_prime=r))
    certificates = {}
    def certify(p):
        if p in certificates:return
        if p<100_000:
            assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
            return
        fs=factors(p-1);g=int(sympy.primitive_root(p))
        assert prod(q**e for q,e in fs)==p-1 and pow(g,p-1,p)==1
        for q,e in fs:
            certify(q)
            assert e>0 and pow(g,(p-1)//q,p)!=1
        certificates[p]=dict(generator=g,factors=fs)
    for p in sorted(prs):certify(p)
    obj=dict(base=53,rows=rows,lucas={str(p):v for p,v in sorted(certificates.items())})
    out=ROOT/'square-chains.json';out.write_text(json.dumps(obj,indent=2)+'\n')
    print('levels',len(rows),'primes',len(prs),'Lucas certificates',len(certificates))
    for row in rows:print(row['level'],row['paths'],row['square_prime'])
if __name__=='__main__': main()
