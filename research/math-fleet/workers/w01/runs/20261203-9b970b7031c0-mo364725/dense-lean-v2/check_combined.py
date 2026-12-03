from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parents[2]
prior = here.parent / 'general-expansion/checkpoint-a2584f88d87c'
dense = here.parent / 'dense-lean/checkpoint-f3bd542c4475/Dense.lean'
parity = here.parent / 'dense-parity/checkpoint-c592904edb80/DenseParity.lean'
paths = [prior/'GeneralExpansion.lean', dense, parity, here/'Stopping.lean',
         here/'Lower.lean', here/'DenseTwice.lean']
hashes = {p.name: sha256(p.read_bytes()).hexdigest() for p in paths}
assert hashes['Dense.lean'] == 'f3bd542c447581865492a143a0ae41f1d81df4899617e679975cb79db4f729b4'
assert hashes['DenseParity.lean'] == 'c592904edb80d8050cd341b87ba25d1108d26d349fc2ce44d6f0e82cbb2688ac'

if '--inside' in sys.argv:
    build = Path('/tmp/mo364725-dense-twice')
    build.mkdir()
    focus = (prior / 'Focused.lean').read_bytes()
    assert sha256(focus).hexdigest() == '034920d31e40e041096dd5c774e9d479a6485b25be90467df7d99c590c0312f2'
    prefix = focus.split(b'namespace W01MO364725.GeneralExpansion')[0]
    statement, reduction = prefix.split(b'namespace OMA.R_mo_364725_R1', 1)
    (build/'OMAStatements').mkdir()
    (build/'OMAReductions').mkdir()
    (build/'OMAStatements/S_mo_364725.lean').write_bytes(statement)
    (build/'OMAReductions/R_mo_364725_R1.lean').write_bytes(
        b'import OMAStatements.S_mo_364725\n\nnamespace OMA.R_mo_364725_R1' + reduction)
    for p in paths:
        shutil.copyfile(p, build/p.name)
    (build/'Audit.lean').write_text('import DenseTwice\n#print axioms W01MO364725.DenseTwice.twice_dense_extension\n')
    env = dict(os.environ, LEAN_PATH=str(build)+':'+os.environ['LEAN_PATH'])
    for stem in ['OMAStatements/S_mo_364725','OMAReductions/R_mo_364725_R1',
                 *(p.stem for p in paths), 'Audit']:
        subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                        '-o',stem+'.olean',stem+'.lean'],cwd=build,env=env,check=True)
    sys.exit(0)

cmd=[str(root/'lean-runtime/run-v2'),sys.executable,str(Path(__file__).resolve()),'--inside']
res=subprocess.run(cmd,cwd=root,capture_output=True,timeout=180)
log=res.stdout+res.stderr
(here/'combined.log').write_bytes(log)
(here/'combined.exit').write_text(str(res.returncode)+'\n')
print(log.decode(),end='')
if res.returncode==0:
    assert log.decode().strip()=="'W01MO364725.DenseTwice.twice_dense_extension' depends on axioms: [propext, Classical.choice, Quot.sound]"
    receipt={'verified_utc':datetime.now(timezone.utc).isoformat(),
             'scope':'strict local Lean kernel check, separate modules using canonical definition bodies and pinned R1 helper bodies; no hosted verdict',
             'statement_git_blob':'94f33fe0d27ee2528a59907c08ccc93217e8ae62','modules':hashes,'command':cmd,
             'exit':0,'result':log.decode().splitlines()}
    (here/'combined-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
sys.exit(res.returncode)
