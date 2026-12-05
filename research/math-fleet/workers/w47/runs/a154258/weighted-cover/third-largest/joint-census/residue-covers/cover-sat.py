#!/usr/bin/env python3
"""Independent finite-orbit check using CaDiCaL and a sequential cardinality CNF.

Usage: python cover-sat.py capacity-4.json exact-4.json
The optional mode 'large' restricts the full/recursive comparison to any tuple
whose lcm is at least the claimed maximum. Each tested SAT model is checked
directly against the original per-period/two-residue constraints.
"""
import argparse
import json
import math
import os
from pathlib import Path
import shutil
import subprocess

def exact_cover(periods, solver):
    universe = math.lcm(*periods)
    clauses = []
    slots = []
    vertex = 0

    def new():
        nonlocal vertex
        vertex += 1
        return vertex

    for r in periods:
        chosen = [new() for _ in range(r)]
        slots.append(chosen)
        prefix_one, prefix_two = None, None
        for bit in chosen:
            one, two = new(), new()
            clauses.append([-bit, one])
            if prefix_one is not None:
                clauses.extend([[-prefix_one, one], [-prefix_two, two],
                                [-prefix_one, -bit, two], [-prefix_two, -bit]])
            prefix_one, prefix_two = one, two
    for j in range(universe):
        clauses.append([x[j % r] for r, x in zip(periods, slots)])
    # The two slots in the first period can always be extended to include any
    # chosen first residue; translation then moves that residue to zero.
    clauses.append([slots[0][0]])
    dimacs = 'p cnf %d %d\n' % (vertex,len(clauses))
    dimacs += ''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
    run = subprocess.run([solver,'-q'],input=dimacs,text=True,capture_output=True)
    assert run.returncode in (10,20),(run.returncode,run.stderr)
    if run.returncode == 20:
        return False
    model = {int(t) for line in run.stdout.splitlines() if line.startswith('v ')
             for t in line.split()[1:] if int(t)>0}
    residues = [{j for j,v in enumerate(vs) if v in model} for vs in slots]
    assert all(len(s)<=2 for s in residues)
    assert all(any(j%r in s for r,s in zip(periods,residues)) for j in range(universe))
    return True

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('capacity',type=Path)
    parser.add_argument('reference',type=Path)
    parser.add_argument('--large',action='store_true')
    parser.add_argument('--solver',default=os.environ.get('CADICAL') or shutil.which('cadical'))
    args=parser.parse_args()
    assert args.solver is not None, 'Set CADICAL or pass --solver with the CaDiCaL executable'
    families=json.loads(args.capacity.read_text())['tuples']
    reference=json.loads(args.reference.read_text())
    accepted={tuple(xs) for xs in reference['tuples']}
    threshold=reference['largest'] if args.large else 1
    cache={}
    def test(qs):
        key=tuple(sorted(qs))
        if key not in cache:
            cache[key]=exact_cover(key,args.solver)
        return cache[key]
    results={'checked':0,'full':0,'all_fibers':0,'threshold':threshold,'k':len(families[0])}
    for xs in families:
        k=len(xs)
        if math.lcm(*xs)<threshold:
            continue
        results['checked']+=1
        ok=test(xs)
        if ok:
            results['full']+=1
        for mask in range(1,(1<<k)-1):
            if not ok:break
            stride=math.lcm(*(x for i,x in enumerate(xs) if mask & (1<<i)))
            qs=[x//math.gcd(x,stride) for i,x in enumerate(xs) if not mask & (1<<i)]
            ok=test(qs)
        assert ok==(tuple(xs) in accepted),xs
        if ok:results['all_fibers']+=1
    results['distinct_CNF_instances']=len(cache)
    results['solver_version']=subprocess.check_output([args.solver,'--version'],text=True).strip()
    print(json.dumps(results,sort_keys=True))

if __name__=='__main__':
    main()
