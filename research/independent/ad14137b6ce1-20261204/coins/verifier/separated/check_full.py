"""Compile the separated-mask theorem against the already checked core module."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import re
from shutil import copyfile
import subprocess

base = Path(__file__).resolve().parent
runtime = base.parents[2] / 'verifier'
staging = runtime / 'scratch-modules'
source = base/'SeparatedCoinMasks.lean'
staged = staging/source.name
object_file = staging/'out/SeparatedCoinMasks.olean'
core = base/'SeparatedCoinDigits.lean'
core_object = staging/'out/SeparatedCoinDigits.olean'
core_receipt = json.loads((base/'core-receipt.json').read_text())
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

assert digest(core_object) == core_receipt['olean_sha256']
assert digest(core) == core_receipt['source_sha256']
copyfile(source,staged)
command = [str(runtime/'run.sh'),'probe',source.stem]
log = base/'full.log'
start = datetime.now(timezone.utc)
for retry in range(4):
    with log.open('w') as f:
        result = subprocess.run(command,stdout=f,stderr=subprocess.STDOUT,timeout=600)
    if result.returncode != 75:
        break
    print(f'exclusive runtime lock busy, attempt {retry+1}', flush=True)
print(log.read_text(), end='')
if result.returncode:
    raise SystemExit(result.returncode)
axioms = re.search(r"'IndependentCoins489584.Separated.exists_separated_longer' depends on axioms: \[([^\]]+)\]",log.read_text(),re.S)
assert axioms and set(x.strip() for x in axioms[1].split(',')) == {'propext','Classical.choice','Quot.sound'}
assert digest(source)==digest(staged)
pins = json.loads((runtime/'pins.json').read_text())
receipt = {
    'scope':'Separated longer side of exact finite dyadic masks; MO 489584 auxiliary',
    'theorem':'IndependentCoins489584.Separated.exists_separated_longer',
    'root_verdict':None,'exit_code':0,
    'start_utc':start.isoformat(),'finish_utc':datetime.now(timezone.utc).isoformat(),
    'command':command,'actual_command':['lean','-R',str(staging),'-o',str(object_file),str(staged)],
    'exclusive_runtime_lock':'/workspace/scratch/993f2fea07fd/lean-env/runtime.lock',
    'lean':pins['lean_version'],'formal_conjectures':pins['fc_commit'],'mathlib':pins['package_revisions']['mathlib'],
    'axioms':[x.strip() for x in axioms[1].split(',')],
    'source_sha256':digest(source),'compiled_source_sha256':digest(staged),
    'olean_sha256':digest(object_file),'log_sha256':digest(log),
    'core_source_sha256':digest(core),'core_olean_sha256':digest(core_object),
}
(base/'full-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('Validated hashes and axiom report.')
