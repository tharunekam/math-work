"""Replay a private rank-two auxiliary against the pinned registered definitions."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import copyfile
import subprocess
import sys

base = Path(__file__).resolve().parent
runtime = base.parents[2] / 'verifier'
staging = runtime / 'scratch-modules'
module = sys.argv[1] if len(sys.argv)>1 else 'GateEventEnvelope'
assert re.fullmatch('Gate[A-Za-z0-9]+', module)
source = base / (module+'.lean')
staged = staging / source.name
object_file = staging/'out'/(module+'.olean')
copyfile(source, staged)
command = [str(runtime/'run.sh'),'probe',module]
log = base / (module+'.log')
start = datetime.now(timezone.utc)
for attempt in range(8):
    with log.open('w') as f:
        result = subprocess.run(command,stdout=f,stderr=subprocess.STDOUT,timeout=600)
    if result.returncode != 75:
        break
    print(f'exclusive runtime lock busy, attempt {attempt+1}',flush=True)
print(log.read_text(),end='')
if result.returncode:
    raise SystemExit(result.returncode)
expected = re.findall(r'^#print axioms (\S+)',source.read_text(),re.M)
reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log.read_text(),re.S))
empty = re.findall(r"'([^']+)' does not depend on any axioms", log.read_text())
assert expected and set(expected)==set(reports)|set(empty)
axioms = {t:[s.strip() for s in b.split(',')] for t,b in reports.items()}
axioms.update({t:[] for t in empty})
assert all(set(row) <= {'propext','Classical.choice','Quot.sound'} for row in axioms.values())
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
assert digest(source)==digest(staged)
pins=json.loads((runtime/'pins.json').read_text())
imports={}
for dep in re.findall(r'^import (\S+)',source.read_text(),re.M):
    if dep=='OMAStatements.S_mo_489584':
        src=runtime/'fc/OMAStatements/S_mo_489584.lean'
        obj=runtime/'fc/.lake/build/lib/lean/OMAStatements/S_mo_489584.olean'
        assert digest(src)=='445c58dcf872bdf39f7e880dce8f3639a6d9b78fa49d82325dbb33c6c071bdb9'
    elif dep.startswith('Mathlib'):
        continue
    else:
        depbase=base.parent/'bin-certificates' if dep in {'FiniteBinOccupancy','AllShiftBins','CorridorBinArithmetic'} else base
        src=depbase/(dep+'.lean')
        obj=staging/'out'/(dep+'.olean')
        dependency=json.loads((depbase/(dep+'-receipt.json')).read_text())
        assert dependency['exit_code']==0
        assert dependency['source_sha256']==digest(src)
        assert dependency['olean_sha256']==digest(obj)
    imports[dep]={'source_sha256':digest(src),'olean_sha256':digest(obj)}
receipt={'scope':'Small finite coin covering gates, kernel-checked auxiliary','root_verdict':None,
         'exit_code':0,'start_utc':start.isoformat(),'finish_utc':datetime.now(timezone.utc).isoformat(),
         'command':command,'actual_command':['lean','-R',str(staging),'-o',str(object_file),str(staged)],
         'exclusive_runtime_lock':'/workspace/scratch/993f2fea07fd/lean-env/runtime.lock',
         'lean':pins['lean_version'],'formal_conjectures':pins['fc_commit'],'mathlib':pins['package_revisions']['mathlib'],
         'axioms':axioms,'source_sha256':digest(source),'compiled_source_sha256':digest(staged),
         'olean_sha256':digest(object_file),'log_sha256':digest(log),'imports':imports}
(base/(module+'-receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
