"""Replay the closed 8/23 independence cap and all its physical selector inequalities."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile
from geometry import REGULAR, cap_simplex, generate
from fractions import Fraction

here = Path(__file__).resolve().parent
proof = json.loads((here/'certificate-8-23.json').read_bytes())
branches, leaves = proof['splits'], proof['leaves']
assert proof['cap'] == [8, 23]
assert not set(branches).intersection(leaves)
assert set(branches) | set(leaves) == {''} | {p+s for p in branches for s in 'PN'}
_, _, base, extra = cap_simplex(*proof['cap'])

def radial_limit(file, relative):
    lines = file.read_text().splitlines()
    assert len(lines)-2 == int(lines[0].split()[0])
    worst = Fraction(0)
    for row in lines[2:]:
        v = list(map(int,row.split()))
        mass = sum(v)
        distance = Fraction(sum(abs(62*x-mass*h) for x,h in zip(v,REGULAR)),124*mass)
        worst = max(worst,distance)
    a, a0 = Fraction(8,23), Fraction(21,62)
    return a+(a-a0)*(1-Fraction(*relative))/(25*worst), worst

with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    def vertices(path):
        return work/('root'+path+'.txt')
    def native(name):
        binary = work/name
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20', '-UNDEBUG',
                        here/(name+'.cpp'), '-o', binary], check=True)
        return binary
    splitter = native('split-facets')
    verifier = native('verify-orders')
    print('Root vertices', generate(*proof['cap'], vertices('')), flush=True)
    for p in sorted(branches, key=len):
        ancestors = [[(1 if p[i] == 'P' else -1)*x for x in branches[p[:i]]]
                     for i in range(len(p))]
        active = base + extra + ancestors
        rows = work/'rows.txt'
        rows.write_text(str(len(active))+'\n'+''.join(' '.join(map(str,r))+'\n'
                        for r in [*active,branches[p]]))
        subprocess.run([splitter,vertices(p),rows,vertices(p+'P'),vertices(p+'N')],check=True)
    radial = []
    for p, result in leaves.items():
        assert hashlib.sha256(vertices(p).read_bytes()).hexdigest() == result['vertices_sha256']
        orders = work/'orders.txt'
        orders.write_text(str(len(result['rules']))+'\n'+''.join(' '.join(map(str,[t]+o))+'\n'
                          for t,o in result['rules']))
        verified = json.loads(subprocess.check_output([verifier, vertices(p), orders]))
        assert verified == result['checked']
        limit, distance = radial_limit(vertices(p),verified["worst_relative_cost"])
        radial.append((limit,p,distance))
        print(p, json.dumps(verified), "TV", distance, flush=True)
    assert min(radial) == (Fraction(26569640726249,76387676387600),"NN",Fraction(722,2139))
    print("Radial threshold",min(radial)[0])
