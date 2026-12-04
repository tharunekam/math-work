"""Check the generic failed-mask transfer through the shared runtime lock."""
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
import json,re,subprocess

base=Path(__file__).resolve().parent
runtime=base.parents[2]/'verifier'
staging=runtime/'scratch-modules'
source=base/'FailedMaskTransfer.lean';staged=staging/source.name
obj=staging/'out/FailedMaskTransfer.olean'
dependency=base.parent/'ProtectedCoinMasks.lean'
dep_obj=staging/'out/ProtectedCoinMasks.olean'
known=json.loads((base.parent/'kernel-receipt.json').read_text())
digest=lambda p:sha256(p.read_bytes()).hexdigest()
assert digest(dependency)==known['lean_source_sha256']
assert digest(dep_obj)==known['olean_sha256']
copyfile(source,staged)
command=[str(runtime/'run.sh'),'probe',source.stem]
start=datetime.now(timezone.utc)
with (base/'transfer.log').open('w') as log:
    result=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT,timeout=600)
print((base/'transfer.log').read_text(),end='')
if result.returncode:raise SystemExit(result.returncode)
text=(base/'transfer.log').read_text()
match=re.search(r"'IndependentCoins489584.Corridor.failed_descending_mask_ray' depends on axioms: \[([^\]]*)\]",text,re.S)
assert match
axioms={x.strip() for x in match[1].split(',') if x.strip()}
assert axioms<={'propext','Classical.choice','Quot.sound'}
assert digest(source)==digest(staged)
pins=json.loads((runtime/'pins.json').read_text())
record={'scope':'generic failed descending mask yields a bounded-rank dyadic ray',
        'root_verdict':None,'exit_code':0,'start_utc':start.isoformat(),
        'finish_utc':datetime.now(timezone.utc).isoformat(),'command':command,
        'exclusive_runtime_lock':'/workspace/scratch/993f2fea07fd/lean-env/runtime.lock',
        'lean':pins['lean_version'],'formal_conjectures':pins['fc_commit'],
        'mathlib':pins['package_revisions']['mathlib'],'axioms':sorted(axioms),
        'source_sha256':digest(source),'compiled_source_sha256':digest(staged),
        'olean_sha256':digest(obj),'log_sha256':digest(base/'transfer.log'),
        'dependency_source_sha256':digest(dependency),'dependency_olean_sha256':digest(dep_obj)}
(base/'transfer-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print('Checked transfer source and standard axioms.')
