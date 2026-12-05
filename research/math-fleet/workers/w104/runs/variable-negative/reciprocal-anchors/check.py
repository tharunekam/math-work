"""Compile and reimport both original-field descent certificates with pinned dependencies."""
import hashlib,json,os,shutil,subprocess,zipfile
from pathlib import Path

root=Path(os.environ['GITHUB_WORKSPACE'])
packet=Path(__file__).resolve().parent
out=root/'anchor-evidence';obj=out/'checked';obj.mkdir(parents=True,exist_ok=True)
def sha(data):return hashlib.sha256(data).hexdigest()
version=subprocess.check_output(['lean','--version'],text=True).strip()
archive=root/'verified-archives/base.zip'
assert sha(archive.read_bytes())=='936f63327f6dfb781a1d57c6336f900d489f3d5430282619e37dad5be96dae35'
with zipfile.ZipFile(archive) as z:
    receipt=json.loads(z.read('results/result.json'))
    assert receipt['version']==version and receipt['commit']=='07cc3bbb1d9a20ce8256f02650fb0645299b72ba'
    for row in receipt['modules']:
        assert row['accepted'] and row['exit_code']==0
        path=Path(row['module']).with_suffix('.olean');target=obj/path
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(z.read('compiled-sources/'+str(path)))
        if str(path)=='OMAStatements/S_oeis_a401119.olean':
            assert row['sha256']==sha((root/'checker/statements/oeis-a401119.lean').read_bytes())
prior=[str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join([str(obj),*prior])
subprocess.run(['python3',str(packet/'segment.py'),str(obj)],check=True)
shutil.copyfile(packet/'DescentSteps.lean',obj/'DescentSteps.lean')
for name in ['SevenCanonical','MidpointCanonical']:
    shutil.copyfile(packet/'modules'/(name+'.lean'),obj/(name+'.lean'))
names=(obj/'order.txt').read_text().splitlines()+['SevenCanonical','MidpointCanonical','Reimport']
(obj/'Reimport.lean').write_text('import SevenCanonical\nimport MidpointCanonical\n#print axioms MathFleet.W104.DescentSeven.original_field_six\n#print axioms MathFleet.W104.DescentMidpoint.original_field_six\n')
records=[]
for name in names:
    src=obj/(name+'.lean');target=src.with_suffix('.olean')
    result=subprocess.run(['lean','-j1','-o',str(target),str(src)],cwd=obj,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    output=result.stdout;(out/(name+'.log')).write_text(output)
    audits=[l for l in output.splitlines() if 'depends on axioms:' in l or 'does not depend on any axioms' in l]
    ok=result.returncode==0 and target.is_file() and target.stat().st_size>0 and all(t not in output for t in ['warning:','error:','sorryAx'])
    ok=ok and len(audits)==(2 if name.endswith('Anchor') or name=='Reimport' else 1)
    for l in audits:
        if 'depends on axioms:' in l:ok=ok and set(l.rsplit('[',1)[1].rstrip(']').split(', '))<={'propext','Quot.sound','Classical.choice'}
    records.append(dict(module=name,source_sha256=sha(src.read_bytes()),accepted=bool(ok),axioms=audits))
    (out/'result.json').write_text(json.dumps(dict(accepted=bool(ok and name=='Reimport'),commit=os.environ['GITHUB_SHA'],lean=version,records=records),indent=2)+'\n')
    print(name,ok,flush=True)
    if not ok:raise RuntimeError(output[-5000:])
