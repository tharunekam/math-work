"""Check the physical union of the two closed original C00 strata using their verified Lean objects."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('regional_kernel',HERE/'kernel.py')
k=importlib.util.module_from_spec(spec)
spec.loader.exec_module(k)
root=Path.cwd()
request=k.read(HERE/'pair-c00-request.json')
bridge=HERE.parent
assert k.digest(bridge/'H1Cell00OneLightSeven.lean')==request['aggregation_sha256']
assert k.run(['git','rev-parse','HEAD'],k.FORMAL)==k.FORMAL_PIN
assert k.run(['git','rev-parse','HEAD'],k.FORMAL/'.lake/packages/mathlib')==k.MATHLIB
assert k.run(['git','rev-parse','HEAD'],root/'checker')==k.ORIGIN
(k.FORMAL/'OMAReductions').mkdir(exist_ok=True)
with (k.FORMAL/'lakefile.toml').open('a') as f:
    f.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
for f in (root/'checker/reductions').glob('*.lean'):
    shutil.copyfile(f,k.FORMAL/'OMAReductions'/('R_'+f.stem.replace('.','_')+'.lean'))
subprocess.run(['lake','build',k.ROOT],cwd=k.FORMAL,check=True)
vars={}
for key in ('LEAN_PATH','LD_LIBRARY_PATH'):
    s=k.run(['lake','env','sh','-c',f'printf %s "${key}"'],k.FORMAL)
    if key=='LEAN_PATH':
        lib=k.FORMAL/'.lake/build/lib/lean'
        assert (lib/Path(*k.ROOT.split('.')).with_suffix('.olean')).is_file()
        s=':'.join([str(lib),*[x for x in s.split(':') if x and x not in (str(lib),str(k.FORMAL))],str(k.FORMAL)])
    vars[key]=s.replace(str(root),'@WORK@').replace(os.environ['RUNNER_TEMP'],'@TEMP@')
k.write(k.SH/'runtime.json',{'vars':vars,'formal':k.FORMAL_PIN,'mathlib':k.MATHLIB,'upstream':k.ORIGIN,'lean':k.run(['lean','--version'])})
imported={}
origins=[]
for label in ('negative','fourth'):
    need=request[label];p=root/label/'receipts';v=k.read(p/'verdict.json')
    assert v['verified'] and v['runtime']['github_sha']==need['commit'] and v['runtime']['lean']==k.read(k.SH/'runtime.json')['lean']
    assert v['runtime']['formal']==k.FORMAL_PIN and v['runtime']['mathlib']==k.MATHLIB and v['runtime']['upstream']==k.ORIGIN
    assert v['archive']==need['archive_sha256'] and v['target']==need['wrapper_target'] and set(v['axioms'])<={'propext','Classical.choice','Quot.sound'}
    region=need['namespace'].split('.')[-1]
    m=k.read(p/f'W113Vega13-{region}-olean.json')
    assert m['namespace']==need['namespace'] and m['theorem']==v['target'] and m['source_sha256']==v['source']
    assert m['module_sources'][need['wrapper_module']]==v['wrapper_sha256']==need['wrapper_sha256']
    tar=p/m['archive'];assert k.digest(tar)==m['sha256']==v['regional_olean_export']['sha256']
    seen=set()
    with subprocess.Popen(['zstd','-dcq',str(tar)],stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout,mode='r|') as files:
            for obj in files:
                name=obj.name;assert obj.isfile() and name==Path(name).name and name not in seen and name in m['file_sha256']
                seen.add(name);tmp=k.FORMAL/(name+'.receiving')
                with tmp.open('wb') as out:shutil.copyfileobj(files.extractfile(obj),out)
                h=k.digest(tmp);assert m['file_sha256'][name]==h and (name not in imported or imported[name]==h)
                imported[name]=h;tmp.replace(k.FORMAL/name)
        assert proc.wait()==0
    assert seen==set(m['file_sha256'])
    origins.append({'label':label,'run':need['run'],'commit':need['commit'],'wrapper':v['target'],'archive_sha256':m['sha256']})
shutil.copyfile(bridge/'H1Cell00OneLightSeven.lean',k.FORMAL/'H1Cell00OneLightSeven.lean')
r=k.compile_one('H1Cell00OneLightSeven')
log=(k.RECEIPTS/'H1Cell00OneLightSeven.log').read_text()
targets={}
for name in ('sparse_of_one_light','cell_zero_of_both_heavy'):
    target='W113Vega13.OriginalTwoSevenMasks.'+name
    found=re.search(re.escape(target)+r"'? depends on axioms:\s*\[([^\]]*)\]",log,re.S)
    if found:ax=sorted(s.strip() for s in found[1].split(',') if s.strip())
    else:assert target in log and 'does not depend on any axioms' in log;ax=[]
    assert set(ax)<={'propext','Classical.choice','Quot.sound'};targets[target]=ax
report={'verified':True,'sources':origins,'source_sha256':r['source_sha256'],'targets':targets,'outputs':r['outputs'],'distinct_imported_objects':len(imported),'runtime':k.read(k.SH/'runtime.json')}
k.write(k.RECEIPTS/'C00-paired-verdict.json',report)
for name in r['outputs']:shutil.copyfile(k.FORMAL/name,k.RECEIPTS/name)
print(json.dumps(report),flush=True)
