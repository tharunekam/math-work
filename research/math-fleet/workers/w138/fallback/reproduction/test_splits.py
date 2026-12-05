import json
import os
import sys
from pathlib import Path
root = Path.cwd().resolve()
os.chdir(root / 'w138-solver-local')
sys.path.insert(0, str(Path('verification/w138-e107-solver').resolve()))
import solve as finite

runner='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
pins = finite.PINS
trials = sys.argv[1:] or ['345','79a','69a','234','abc','123','35c','38b']
for spec in trials:
    for truth in (False,True):
        tag = spec + str(int(truth))
        extra = tuple(tuple(int(c,16) for c in s[:3])+(s[3]=='1',) for s in tag.split('+'))
        finite.geometric_cnf.FIXED = pins + extra
        finite.VARS, finite.ROWS = finite.geometric_cnf.instance()
        finite.OUT = root / 'w138-split' / tag
        finite.OUT.mkdir(exist_ok=True)
        cert = finite.OUT/'trial.json'
        if cert.exists():
            print(tag,cert.read_text().strip(), flush=True)
            continue
        cnf = finite.OUT/'instance.cnf'
        finite.dimacs(cnf,list(range(1,len(finite.VARS)+1)))
        result = finite.solve(19, runner, cnf)
        result['extra_pins']=extra
        cert.write_text(json.dumps(result)+'\n')
        print(tag, result['rup_steps'],result['hint_references'],flush=True)
