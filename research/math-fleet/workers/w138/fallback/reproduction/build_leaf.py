"""Assemble each certified split's verified geometric core, pending its canonical leaf adapter."""
import hashlib
import json
import os
import sys
from pathlib import Path
root = Path.cwd().resolve()
os.chdir(root/'w138-solver-local')
local = Path('verification/w138-e107-solver').resolve()
sys.path.insert(0, str(local))
import solve
import assemble as compact
old = solve.PINS
for tag in sys.argv[1:]:
    path = root/'w138-split'/tag
    result = json.loads((path/'trial.json').read_text())
    extra = tuple(tuple(p) for p in result['extra_pins'])
    solve.geometric_cnf.FIXED = old+extra
    compact.PINS = old+extra
    scratch=path/'assembly.in'
    row=compact.assemble(path/result['file'], local/'SemanticToH1.lean', scratch)
    content=scratch.read_text()
    geom = content.split('end W93Geom\n') 
    assert len(geom)==3
    core='end W93Geom\n'.join(geom[:2])+'end W93Geom\n'
    dest=path/'Finite.lean'
    dest.write_text(core)
    scratch.unlink()
    row['geometry_core_bytes']=dest.stat().st_size
    row['geometry_core_sha256']=hashlib.sha256(dest.read_bytes()).hexdigest()
    row['extra_pins']=extra
    row['prepared_artifact']='Geometric theorem W93Geom.finiteOutcome. Canonical leaf adapter pending.'
    (path/'size.json').write_text(json.dumps(row,indent=2)+'\n')
    print(tag,row['geometry_core_bytes'],row['bytes'],flush=True)
