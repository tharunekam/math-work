"""Rebuild the registered H4 sign table and independently replay each CaDiCaL witness."""
import hashlib
import json
import os
from pathlib import Path
import sys
import time

WORKER = Path(__file__).resolve().parent
SUPPORT = Path(os.environ['E107_SUPPORT']).resolve()
os.chdir(SUPPORT)
sys.path.insert(0, str(SUPPORT / 'verification/w138-e107-solver'))
import solve

TARGET = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4'
PINS = ((6,7,8,True),(6,7,9,True),(6,8,9,False),(7,8,9,False),(4,5,6,True),(9,10,11,True),(8,9,10,False),(2,3,4,False))
def solve_case(label, seed, cadical):
    extra = tuple(tuple(int(c,16) for c in token[:3]) + (bool(int(token[3])),)
                  for token in label.split('+') if token != 'root')
    if any(len(set(t[:3])) != 3 or tuple(sorted(t[:3])) != t[:3] for t in extra):
        raise ValueError(label)
    solve.PINS = PINS + extra
    solve.geometric_cnf.FIXED = solve.PINS
    solve.TARGET = TARGET
    solve.VARS, solve.ROWS = solve.geometric_cnf.instance()
    solve.OUT = WORKER / 'cases' / label / str(seed)
    solve.OUT.mkdir(parents=True, exist_ok=True)
    cnf = solve.OUT / 'input.cnf'
    solve.dimacs(cnf, list(range(1,len(solve.VARS)+1)))
    data = cnf.read_bytes()
    start = time.monotonic()
    row=solve.solve(seed, cadical, cnf)
    row.update(problem=TARGET, units=solve.PINS, label=label, seconds=round(time.monotonic()-start,3),
               variables=len(solve.VARS), input_rows=len(solve.ROWS), input_sha256=hashlib.sha256(data).hexdigest())
    (solve.OUT / 'receipt.json').write_text(json.dumps(row, indent=2)+'\n')
    cnf.unlink()
    print(label,seed,row['verdict'],row.get('rup_steps'),row.get('hint_references'),flush=True)
if __name__=='__main__':
    solve_case(sys.argv[1], int(sys.argv[2]), sys.argv[3])
