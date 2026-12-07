"""Replay the closed 8/23 independence cap and all its physical selector inequalities."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile
from geometry import cap_simplex, generate

here = Path(__file__).resolve().parent
proof = json.loads((here/'certificate-8-23.json').read_bytes())
branches, leaves = proof['splits'], proof['leaves']
assert proof['cap'] == [8, 23]
assert not set(branches).intersection(leaves)
assert set(branches) | set(leaves) == {''} | {p+s for p in branches for s in 'PN'}
_, _, base, extra = cap_simplex(*proof['cap'])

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
    for p, result in leaves.items():
        assert hashlib.sha256(vertices(p).read_bytes()).hexdigest() == result['vertices_sha256']
        orders = work/'orders.txt'
        orders.write_text(str(len(result['rules']))+'\n'+''.join(' '.join(map(str,[t]+o))+'\n'
                          for t,o in result['rules']))
        verified = json.loads(subprocess.check_output([verifier, vertices(p), orders]))
        assert verified == result['checked']
        print(p, json.dumps(verified), flush=True)
