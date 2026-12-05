"""Look for a smaller ordered point set which already forces the W140 H4.R1.H1 conclusion."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--solver',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
from geometric_cnf import instance

variables, rows = instance()
members = {i: set(v[1:] if v[0] == "color" else v[2:]) for i, v in enumerate(variables, 1)}
rows_with_points = [(set().union(*(members[abs(lit)] for lit in clause)), clause) for _, clause in rows]
results = []
for vertex in range(16):
    clauses = [clause for points, clause in rows_with_points if vertex not in points]
    dimacs = 'p cnf %d %d\n' % (len(variables),len(clauses)) + ''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
    run = subprocess.run([str(args.solver), '-q'], input=dimacs, capture_output=True, text=True, timeout=90)
    verdict = {10:'SAT',20:'UNSAT'}.get(run.returncode)
    if not verdict:
        raise RuntimeError((vertex,run.returncode,run.stderr[-300:]))
    result = {'deleted':vertex, 'clauses':len(clauses), 'verdict':verdict,
              'cnf_sha256':hashlib.sha256(dimacs.encode()).hexdigest()}
    if verdict == 'SAT':
        literals = [int(t) for s in run.stdout.splitlines() if s.startswith('v ') for t in s.split()[1:] if int(t)]
        model = set(literals)
        assert len({abs(x) for x in model}) == len(model)
        assert all(any(x in model for x in c) for c in clauses)
        result['true_variables'] = format(sum(1 << (x-1) for x in model if x>0),'x')
    results.append(result)
    print(vertex,verdict,flush=True)
args.output.write_text(json.dumps(results,indent=2)+'\n')
