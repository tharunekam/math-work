from datetime import datetime, timezone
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
sources={s:prev/(s+'.lean') for s in ['OMAStatements/S_mo_364725','OMAReductions/R_mo_364725_R1']}
for s,p in sources.items():
    assert hashlib.sha256(p.read_bytes()).hexdigest()==json.loads((prev/'sources.json').read_text())['modules'][s]
sources['ConeCollapse']=here.parent/'codim-three-acyclic/checkpoint-3d30f5ace46a/ConeCollapse.lean'
assert hashlib.sha256(sources['ConeCollapse'].read_bytes()).hexdigest()=='3d30f5ace46a6961168c7e6209441c6391215774c42dab569f8c4e0954e29067'
for stem in ['Cut','Stage','CodimThree']:sources[stem]=here/(stem+'.lean')
theorems=['W01MO364725.CodimThree.missing_pair_across','W01MO364725.CodimThree.initial_stage',
          'W01MO364725.CodimThree.grow_stage','W01MO364725.CodimThree.codim_three_extension']
audit='import CodimThree\n'+''.join('#print axioms '+name+'\n' for name in theorems)
if '--inside' in sys.argv:
    with tempfile.TemporaryDirectory() as folder:
        build=Path(folder)
        env=dict(os.environ,LEAN_PATH=folder+':'+os.environ['LEAN_PATH'])
        for stem,src in sources.items():
            d=build/(stem+'.lean');d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,d)
            subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',stem+'.olean',stem+'.lean'],env=env,cwd=build,check=True)
        (build/'Audit.lean').write_text(audit)
        subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','Audit.lean'],env=env,cwd=build,check=True)
    sys.exit(0)
cmd=[str(root/'lean-runtime/run-v2'),sys.executable,str(Path(__file__).resolve()),'--inside']
result=subprocess.run(cmd,capture_output=True,timeout=180)
log=result.stdout+result.stderr;(here/'combined.log').write_bytes(log);print(log.decode(),end='')
(here/'combined.exit').write_text(str(result.returncode)+'\n')
if result.returncode==0:
    assert log.decode().splitlines()==[f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in theorems]
    receipt={'verified_utc':datetime.now(timezone.utc).isoformat(),'scope':'strict separate-module local kernel proof of all positive dimensions with m=n+3; canonical definitions and required accepted R1 bodies; no hosted verdict',
             'canonical_statement_git_blob':'94f33fe0d27ee2528a59907c08ccc93217e8ae62','accepted_R1_sha256':'b35548f0c8207da0ea1f1625ac87b0a3c8f33412adbfb8f28dc803c7e04ffbf8',
             'modules':{s:hashlib.sha256(p.read_bytes()).hexdigest() for s,p in sources.items()},'exit':0,'command':cmd,'audit':log.decode().splitlines()}
    (here/'combined-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    cp=here/('checkpoint-'+receipt['modules']['CodimThree'][:12]);cp.mkdir(exist_ok=False)
    for stem,src in sources.items():
        d=cp/(stem+'.lean');d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,d)
    for name in ['combined.log','combined.exit','combined-receipt.json','check_combined.py','proof.md']:
        shutil.copyfile(here/name,cp/name)
    (cp/'Audit.lean').write_text(audit)
    modhash=dict(receipt['modules'],Audit=hashlib.sha256(audit.encode()).hexdigest())
    (cp/'sources.json').write_text(json.dumps({'modules':modhash,'canonical_statement_git_blob':receipt['canonical_statement_git_blob'],'accepted_R1_sha256':receipt['accepted_R1_sha256']},indent=2)+'\n')
    shutil.copyfile(prev/'verify.py',cp/'verify.py')
    manifest={str(p.relative_to(cp)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(cp.rglob('*')) if p.is_file()}
    mf=cp/'manifest.json';mf.write_text(json.dumps(manifest,indent=2)+'\n')
    print('frozen',cp.name,hashlib.sha256(mf.read_bytes()).hexdigest())
    for p in cp.rglob('*'):p.chmod(0o555 if p.is_dir() else 0o444)
    cp.chmod(0o555)
sys.exit(result.returncode)
