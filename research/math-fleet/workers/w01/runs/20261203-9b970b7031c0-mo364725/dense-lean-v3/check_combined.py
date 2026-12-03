"""Compile the full 3u−1 theorem from pinned source modules in an ephemeral build."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
root=here.parents[2]
prev=here.parent/'dense-lean-v2/checkpoint-405041f7c2a1'
sources={}
for stem,digest in json.loads((prev/'sources.json').read_text())['modules'].items():
    if stem=='Audit':continue
    p=prev/(stem+'.lean');assert hashlib.sha256(p.read_bytes()).hexdigest()==digest
    sources[stem]=p
for folder,stem,digest in [
    ('dense-support-v3/checkpoint-fc7230bc89fd','ThreeAux','fc7230bc89fd6423dab7c817a0e1700ab0b2fa4d07edbf929b94be0c6443a46c'),
    ('dense-layers-v3/checkpoint-fec27546b46f','Layers','fec27546b46fc7a9c9eec300d56c60e262a9a6d507c98115e89676830e6920f1')]:
    p=here.parent/folder/(stem+'.lean')
    assert hashlib.sha256(p.read_bytes()).hexdigest()==digest
    sources[stem]=p
for stem in ['Patterns','Geometry','DenseThree']:sources[stem]=here/(stem+'.lean')
if '--inside' in sys.argv:
    with tempfile.TemporaryDirectory() as temp:
        build=Path(temp)
        env=dict(os.environ, LEAN_PATH=str(build)+':'+os.environ['LEAN_PATH'])
        for stem,p in sources.items():
            dest=build/(stem+'.lean')
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(p,dest)
            subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                            '-o',stem+'.olean',stem+'.lean'],cwd=build,env=env,check=True)
        (build/'Audit.lean').write_text('import DenseThree\n#print axioms W01MO364725.DenseThree.three_dense_extension\n')
        subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','Audit.lean'],cwd=build,env=env,check=True)
    sys.exit(0)
cmd=[str(root/'lean-runtime/run-v2'),sys.executable,str(Path(__file__).resolve()),'--inside']
res=subprocess.run(cmd,cwd=root,capture_output=True,timeout=180)
log=res.stdout+res.stderr
(here/'combined.log').write_bytes(log)
(here/'combined.exit').write_text(str(res.returncode)+'\n')
print(log.decode(),end='')
if res.returncode==0:
    assert log.decode().strip()=="'W01MO364725.DenseThree.three_dense_extension' depends on axioms: [propext, Classical.choice, Quot.sound]"
    receipt={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'strict local Lean kernel build, separate source modules and full theorem axiom audit; no hosted verdict',
             'statement_git_blob':'94f33fe0d27ee2528a59907c08ccc93217e8ae62',
             'canonical_R1_sha256':'b35548f0c8207da0ea1f1625ac87b0a3c8f33412adbfb8f28dc803c7e04ffbf8',
             'modules':{s:hashlib.sha256(p.read_bytes()).hexdigest() for s,p in sources.items()},
             'command':cmd,'exit':0,'audit':log.decode().splitlines()}
    (here/'combined-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
sys.exit(res.returncode)
