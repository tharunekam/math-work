"""Assemble the concrete seven-sign geometric kernel proof and registered H3 suffix."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

WORK = Path(__file__).resolve().parent
from solve_case import PINS, SUPPORT, TARGET, solve
import assemble
from pack_seed19 import pack
label, seed = sys.argv[1:3]
case = WORK/'cases'/label/seed
receipt = json.loads((case/'receipt.json').read_text())
units=tuple(tuple(x) for x in receipt['units'])
assert tuple(units[:7]) == PINS
solve.PINS = units
solve.TARGET = TARGET
solve.geometric_cnf.FIXED=units
solve.VARS,solve.ROWS = solve.geometric_cnf.instance()
assemble.PINS=units
assemble.TARGET=TARGET
# The old constructor appends a W138-specific bridge. Keep only its general geometric result.
old_adapter = Path(os.environ['E107_OLD_BRIDGE'])
new_adapter = Path(os.environ['E107_NEW_BRIDGE'])
trace=case/receipt['file']
path=case/'explicit.lean'
meta=assemble.assemble(trace,old_adapter,path)
raw=path.read_text()
prefix=raw.split('end W93Geom\n')
assert len(prefix)==3
core='end W93Geom\n'.join(prefix[:2])+'end W93Geom\n'
assert 'namespace W138Bridge' not in core
core=core.replace('/- Finite sixteen-point certificate, using W40 geometric rules, W93 RUP replay, and the W138 seven-pin adapter. -/', '/-! Finite case of Erdős 107 using W40 geometric rules and W93 resolution checking. -/')
core=core.replace('simp_all <;> omega', 'simp_all')
(case/'core.lean').write_text(core)
final=core+'\n'+new_adapter.read_text() if label=='root' else core
f=case/'candidate.lean'
f.write_text(final)
meta.update(target=TARGET,scope='complete candidate' if label=='root' else 'extra-sign geometric lemma',units=units)
meta.update(source_sha256=hashlib.sha256(f.read_bytes()).hexdigest(),source_bytes=f.stat().st_size,within_limit=f.stat().st_size<=524288,geometric_core_bytes=len(core.encode()),source_git_blob=hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0'+f.read_bytes()).hexdigest())
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern)\b',final)
(case/'assembly.json').write_text(json.dumps(meta,indent=2)+'\n')
print(label,seed,meta['source_bytes'],meta['within_limit'],flush=True)
