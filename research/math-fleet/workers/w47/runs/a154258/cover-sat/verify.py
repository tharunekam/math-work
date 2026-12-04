"""Independently replay a finite no-cover certificate using sets of integer shifts."""
import json
from math import prod
from pathlib import Path
from sys import argv


def verify(packet):
    ps = packet['primes']
    assert len(set(ps)) == len(ps) and packet['modulus'] == 2*prod(ps)
    fib = [1, 2]  # F_2 through F_(width+1)
    for _ in range(packet['width']-2):
        fib.append(sum(fib[-2:]))
    height = 2*packet['modulus']-4
    all_shifts = {x+y*y for x in fib for y in fib if (x%2 or y%2)
                  and ((x+y*y)%2)!=packet['parity'] and x+y*y<=height}
    assert len(all_shifts)==packet['shift_count'] and max(all_shifts)==packet['maximum_shift']
    calls=0

    def validate(tree, possible, primes):
        nonlocal calls
        calls+=1
        assert possible
        partitions={}
        maxima={}
        for p in primes:
            groups={}
            for u in possible:
                groups.setdefault(u%p,set()).add(u)
            partitions[p]=groups
            maxima[p]=max(map(len,groups.values()))
        if tree is None:
            assert sum(maxima.values())<len(possible)
            return
        q=tree['prime']
        assert q in primes
        other=[p for p in primes if p!=q]
        budget=sum(maxima[p] for p in other)
        children={str(r):possible-group for r,group in partitions[q].items()
                  if len(possible-group)<=budget}
        assert set(children)==set(tree['branches'])
        for label,remain in children.items():
            validate(tree['branches'][label],remain,other)

    validate(packet['tree'],all_shifts,ps)
    assert calls==packet['nodes']
    return dict(family=packet['family'], nodes=calls, distinct_shifts=len(all_shifts),
                height=height, max_seed_shift=max(all_shifts), full_height_cnf='UNSAT')


if __name__=='__main__':
    print(json.dumps([verify(json.loads(Path(f).read_text())) for f in argv[1:]],indent=2))
