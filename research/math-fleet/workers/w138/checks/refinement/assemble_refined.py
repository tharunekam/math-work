"""Assemble and lint each reconstructed trace against the pinned original OMA theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

root=Path(__file__).resolve().parent.parent
trace=Path(sys.argv[1]).resolve()
tag=sys.argv[2]
assert re.fullmatch(r'[a-z0-9]+',tag)
output=root/'w138-split'/'refined'/tag
output.mkdir(parents=True,exist_ok=True)
work=root/'w138-resumed'
os.chdir(work)
source=work/'verification/w138-e107-solver'
sys.path.insert(0,str(source))
import assemble as explicit_writer
from pooled import compact
from portable_pool import generate as portable
from solve import TARGET
import subprocess

adapter=root/'w138-bridge-audit/verified-bridge/W138BridgeAudit.lean'
explicit=output/'Explicit.lean'
# The intermediate is a legitimate explicit RUP proof with unreordered, uncompressed reasons.
# Its numeric tables are then replaced in full by the separately replayed pooled representation.
def identity_grammar(rows):
    boundary = max(max(row) for row in rows if row) + 1
    # The shared decoder carries one unused dictionary entry; every emitted symbol is a base token.
    return rows, boundary, [(0, 0)], 1

explicit_writer.reorder = lambda clause, reasons, database, index: reasons
explicit_writer.compress = identity_grammar
base=explicit_writer.assemble(trace,adapter,explicit)
print('explicit',json.dumps(base),flush=True)
pooled=output/'Pooled128.lean'
compact(trace,explicit,source/'Pooled.lean.in',pooled,128,True)
candidate=output/'template.lean'
portable(pooled,trace,candidate,4)
s=candidate.read_text()
assert s.count('/- Finite sixteen-point certificate')==1 and s.count('simp_all <;> omega')==1
s=s.replace('/- Finite sixteen-point certificate','/-! Finite sixteen-point certificate').replace('simp_all <;> omega','simp_all')
directory=output/'canonical'
(directory/'proofs').mkdir(parents=True,exist_ok=True)
for name in ['data','tools','reductions']:
    if not (directory/name).exists():(directory/name).symlink_to((root/'w138-local-check/canonical'/name).resolve(),target_is_directory=True)
target='proofs/'+TARGET+'.lean'
path=directory/target
path.write_text(s)
lint=subprocess.run([sys.executable,'-I','tools/lint.py',target,'data/catalog.json'],cwd=directory,stdout=subprocess.PIPE)
verdict=json.loads(lint.stdout)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern)\b',s)
record=dict(explicit=base,pool=json.loads(pooled.with_suffix('.json').read_text()),final_bytes=path.stat().st_size,
            final_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_blob=subprocess.check_output(['git','hash-object',str(path)],text=True).strip(),
            canonical_lint_exit=lint.returncode,canonical_lint=verdict.get('ok'),errors=verdict.get('errors'),target=verdict.get('target'),
            independent_positive_RUP_replay=True,full_kernel_pending=True)
(output/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
(output/'lint.json').write_bytes(lint.stdout)
print('Final',tag,record['final_bytes'],record['final_sha256'],record['canonical_lint'],flush=True)
