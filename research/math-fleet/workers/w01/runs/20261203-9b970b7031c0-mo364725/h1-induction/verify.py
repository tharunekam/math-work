"""Compile the new rank theorem against the frozen supplemental modules."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = next(p for p in here.parents if (p / 'lean-runtime/run-v2').is_file())
prior = root / 'work/mo364725/dense-lean-v3/checkpoint-ab3f55aa6ce7'
inputs = json.loads((prior / 'sources.json').read_text())['modules']
inputs.pop('Audit', None)
new_hash = hashlib.sha256((here / 'LowerRank.lean').read_bytes()).hexdigest()
if '--inside' in sys.argv:
    with tempfile.TemporaryDirectory() as name:
        build = Path(name)
        env = dict(os.environ, LEAN_PATH=name+':'+os.environ['LEAN_PATH'])
        for stem, digest in {**inputs, 'LowerRank': new_hash}.items():
            src = (here if stem == 'LowerRank' else prior) / (stem+'.lean')
            assert hashlib.sha256(src.read_bytes()).hexdigest() == digest
            dest = build / (stem+'.lean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)
            subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',stem+'.olean',stem+'.lean'],env=env,cwd=build,check=True)
        (build / 'Audit.lean').write_text('import LowerRank\n#print axioms W01MO364725.LowerRank.complete_dense_ranks\n#print axioms W01MO364725.LowerRank.lower_skeleton_extension\n')
        subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','Audit.lean'],env=env,cwd=build,check=True)
    sys.exit(0)
cmd=[str(root/'lean-runtime/run-v2'),sys.executable,str(Path(__file__).resolve()),'--inside']
p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=180)
log=(p.stdout+p.stderr).decode()
(here/'check.log').write_text(log)
(here/'check.exit').write_text(str(p.returncode)+'\n')
print(log,end='')
if p.returncode==0:
    assert len(log.splitlines())==2 and all(line.endswith('[propext, Classical.choice, Quot.sound]') for line in log.splitlines())
    rec={'verified_utc':datetime.now(timezone.utc).isoformat(),'source_sha256':new_hash,'modules':inputs,'command':cmd,'exit':0,'log':log.splitlines(),'scope':'local supplemental rank-completion theorem checked in strict Lean against frozen independent proofs; no hosted submission'}
    (here/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
sys.exit(p.returncode)
