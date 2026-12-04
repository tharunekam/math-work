"""Build the CRT-height SAT instance or a checkable finite obstruction to it."""
from argparse import ArgumentParser
import hashlib
import json
from math import prod
from pathlib import Path


FAMILIES = {
    "f120-odd": (1, 36, [3,5,7,11,23,31,41,61,241,2161,2521,20641]),
    "f360-odd": (1, 42, [3,5,7,11,17,19,23,31,41,61,107,181,241,541,2161,2521,8641,
                            20641,109441,103681,10783342081,13373763765986881]),
    "rank36-even": (0, 48, [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 61, 89, 107, 109, 113, 199, 233, 281, 421, 521, 557, 1597, 2207, 2417, 3001, 3571, 19801, 28657, 141961, 514229]),
}


def shifts_for(parity, ceiling, width=None):
    fib = [0,1]
    while (len(fib) < width+2 if width is not None else fib[-1] <= ceiling):
        fib.append(fib[-2]+fib[-1])
    return sorted({u+v*v for u in fib[2:] for v in fib[2:] if (u%2 or v%2)
                   and (u+v*v)%2 != parity and u+v*v <= ceiling})


def write_cnf(primes, shifts, file):
    clauses = []
    var = 0
    ids = {}
    for p in primes:
        group = []
        for r in sorted({u%p for u in shifts}):
            var += 1
            ids[p,r] = var
            group.append(var)
        last = None
        for x in group:
            var += 1
            clauses.append([-x,var])
            if last is not None:
                clauses.extend([[-last,var],[-last,-x]])
            last = var
    for u in shifts:
        clauses.append([ids[p,u%p] for p in primes])
    with file.open('w') as out:
        print('p cnf',var,len(clauses),file=out)
        for c in clauses:
            print(*c,0,file=out)
    return dict(variables=var, clauses=len(clauses), sha256=hashlib.sha256(file.read_bytes()).hexdigest())


def prove(primes, shifts):
    masks = {}
    for p in primes:
        bins = {}
        for i,u in enumerate(shifts):
            bins[u%p] = bins.get(u%p,0) | (1<<i)
        masks[p] = bins
    nodes = 0

    def visit(active, ps):
        nonlocal nodes
        nodes += 1
        if not active:
            raise ValueError('finite shift box admits a cover; enlarge box or extract assignment')
        upper = {p:max((active & m).bit_count() for m in masks[p].values()) for p in ps}
        capacity = sum(upper.values())
        if capacity < active.bit_count():
            return None
        p = max(ps,key=upper.get)
        rest = [q for q in ps if q!=p]
        branches = {}
        for residue,mask in masks[p].items():
            # An empty class is dominated by any occupied class: enlarging
            # the set removed by this prime can only help produce a cover.
            if active & mask:
                left = active & ~mask
                if left.bit_count() <= capacity-upper[p]:
                    branches[str(residue)] = visit(left,rest)
        return dict(prime=p,branches=branches)

    tree = visit((1<<len(shifts))-1,primes)
    return tree, nodes


if __name__ == '__main__':
    ap=ArgumentParser()
    ap.add_argument('family',choices=FAMILIES)
    ap.add_argument('action',choices=['cnf','proof'])
    ap.add_argument('output',type=Path)
    ap.add_argument('--width',type=int)
    args=ap.parse_args()
    parity,width,primes = FAMILIES[args.family]
    modulus = 2*prod(primes)
    if args.action == 'cnf':
        shifts = shifts_for(parity,2*modulus-4)
        result = write_cnf(primes,shifts,args.output)
        print(json.dumps(dict(family=args.family,shift_count=len(shifts),modulus=modulus,**result)))
    else:
        width = args.width or width
        shifts = shifts_for(parity,2*modulus-4,width)
        tree,nodes=prove(primes,shifts)
        packet = dict(family=args.family,modulus=modulus,parity=parity,primes=primes,width=width,
                      shift_count=len(shifts),maximum_shift=max(shifts),nodes=nodes,tree=tree)
        args.output.write_text(json.dumps(packet,sort_keys=True,indent=2)+'\n')
        print(f'{args.family}: no covering assignment, {nodes} proof nodes')
