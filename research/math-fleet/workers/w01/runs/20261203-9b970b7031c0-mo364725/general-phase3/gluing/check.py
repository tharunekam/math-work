from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json, os, shutil, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
root = next(p for p in here.parents if (p/'lean-runtime/run-v2').is_file())
prereqs = root / 'work/mo364725/dense-lean-v3/checkpoint-ab3f55aa6ce7'
sources = json.loads((prereqs/'sources.json').read_text())['modules']
stems = ['OMAStatements/S_mo_364725', 'OMAReductions/R_mo_364725_R1', 'Gluing']
names = ['acyclic_inter_of_union','acyclic_union_of_inter','acyclic_union_iff_inter','isComplex_union','hasDim_union_of_card_le']
if '--inside' in sys.argv:
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(build)+':'+os.environ['LEAN_PATH'])
        for stem in stems:
            src = (here if stem == 'Gluing' else prereqs)/(stem+'.lean')
            if stem in sources:
                assert sha256(src.read_bytes()).hexdigest() == sources[stem]
            dest = build/(stem+'.lean')
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(src,dest)
            subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',stem+'.olean',stem+'.lean'],cwd=build,env=env,check=True)
        (build/'Audit.lean').write_text('import Gluing\n' + ''.join('#print axioms W01MO364725.Gluing.' + n + '\n' for n in names))
        subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','Audit.lean'],cwd=build,env=env,check=True)
    sys.exit(0)
cmd = [str(root/'lean-runtime/run-v2'),sys.executable,str(Path(__file__).resolve()),'--inside']
res = subprocess.run(cmd,capture_output=True,timeout=240)
log=res.stdout+res.stderr
(here/'separate.log').write_bytes(log)
(here/'separate.exit').write_text(str(res.returncode)+'\n')
print(log.decode(),end='')
if res.returncode == 0:
    assert log.decode().splitlines()[:3]==["'W01MO364725.Gluing."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names[:3]]
    assert all(('sorryAx' not in line and all(a in ['propext','Classical.choice','Quot.sound'] for a in line.split('[')[-1].rstrip(']').split(', '))) for line in log.decode().splitlines())
    (here/'receipt.json').write_text(json.dumps({'verified_utc':datetime.now(timezone.utc).isoformat(),'scope':'local strict separate Lean modules; canonical definition bodies and accepted R1 helper bodies','statement_blob':'94f33fe0d27ee2528a59907c08ccc93217e8ae62','modules':{s:sources[s] for s in stems[:-1]},'source_sha256':sha256((here/'Gluing.lean').read_bytes()).hexdigest(),'exit':0,'command':cmd,'axioms':log.decode().splitlines()},indent=2)+'\n')
sys.exit(res.returncode)
