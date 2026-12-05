"""Compile three exact finite outcomes in pinned Lean, then apply the canonical three-case reduction."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

args=sys.argv[1:]
adapter_only=args[:1]==['--adapter-only']
packet,canonical,formal,out=(Path(x).resolve() for x in (args[1:] if adapter_only else args))
native=packet/'native'
sys.path.insert(0,str(native))
from render import TARGET,generate
out.mkdir(exist_ok=True,parents=True)
obj=out/'objects';obj.mkdir(exist_ok=True)
source=out/'sources';source.mkdir(exist_ok=True)
logs=out/'logs';logs.mkdir(exist_ok=True)
def call(args,where):
    return subprocess.check_output(args,cwd=where,text=True).strip()
def dump(path,value):
    path.write_text(json.dumps(value,indent=2)+'\n')
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def run(label,args,cwd,env=None,limit=5400):
    start=time.monotonic()
    with (logs/(label+'.log')).open('w') as f:
        r=subprocess.run(args,cwd=cwd,stdout=f,stderr=subprocess.STDOUT,env=env,timeout=limit)
    dump(logs/(label+'.json'),dict(command=args,exit=r.returncode,seconds=round(time.monotonic()-start,3),
                                   log_sha256=digest(logs/(label+'.log'))))
    if r.returncode:
        print((logs/(label+'.log')).read_text()[-3000:],flush=True)
    r.check_returncode()

git=lambda repo,*tasks:call(['git',*tasks],repo)
assert git(canonical,'rev-parse','HEAD')=='cb25c278f8ceed14e7db07860111e339a0204381'
assert git(formal,'rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert json.loads((canonical/'data/catalog.json').read_text())['meta']['upstreamCommit']==git(formal,'rev-parse','HEAD')
assert (formal/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
pins=json.loads((formal/'lake-manifest.json').read_text())['packages']
for pkg in pins:
    assert git(formal/'.lake/packages'/pkg['name'],'rev-parse','HEAD')==pkg['rev']
assert git(formal/'.lake/packages/mathlib','rev-parse','HEAD')=='0df444a360eaa60ab8c11dca51a86af692955474'
lean=call(['elan','which','lean'],formal)
version=call([lean,'--version'],formal)
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
canon_pins=json.loads((native/'ancestors.json').read_text())
staged=formal/'OMAReductions';staged.mkdir(exist_ok=True)
for name,oid in canon_pins.items():
    assert git(canonical,'hash-object',name)==oid
    p=Path(name)
    shutil.copyfile(canonical/p,staged/('R_'+p.stem.replace('.','_')+'.lean'))
spec=formal/'lakefile.toml'
text=spec.read_text()
assert 'name = "OMAReductions"' not in text
spec.write_text(text+'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
module='OMAReductions.R_'+(TARGET+'.R1').replace('.','_')
run('canonical-import',['lake','build',module],formal,limit=2400)
paths=[str((formal/k).resolve()) for k in call(['lake','env','printenv','LEAN_PATH'],formal).split(os.pathsep) if k]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(obj),*paths]))
def compile_(name):
    file=source/(name+'.lean')
    if not file.is_file():raise FileNotFoundError(file)
    run(name,[lean,'-j1','-M','4300','-DmaxRecDepth=100000','-DmaxHeartbeats=0',
              '-o',str(obj/(name+'.olean')),str(file.name)],source,env)
def fresh(label,modules,names):
    raw=''.join('import '+m+'\n' for m in modules)+''.join('#print axioms '+s+'\n' for s in names)
    file=source/(label+'.lean');file.write_text(raw)
    run(label,[lean,'-j1',file.name],source,env)
    outlog=(logs/(label+'.log')).read_text()
    axioms={}
    for s in names:
        rows=[r for r in outlog.splitlines() if r.startswith("'"+s+"' ")]
        assert len(rows)==1,(s,rows)
        row=rows[0];m=re.fullmatch("'"+re.escape(s)+r"' depends on axioms: \[([^\]]*)\]",row)
        if m:found=set(m[1].split(', '))
        else:
            assert row=="'"+s+"' does not depend on any axioms"
            found=set()
        assert found<={'propext','Classical.choice','Quot.sound'},(s,found)
        axioms[s]=sorted(found)
    dump(logs/(label+'-axioms.json'),axioms)
inbound=(packet/'RegisteredBridge.lean').read_text()
a=inbound.index('namespace W40Coloring');b=inbound.index('end W40Coloring',a)+len('end W40Coloring')
shared=(native/'FiniteRules.lean').read_text()
packet_part=inbound[a:inbound.index('end W40Coloring',a)].strip()
assert packet_part in shared
adapt='import FiniteRules\n'+inbound[:a]+inbound[b:]
(source/'CanonicalAdapter.lean').write_text(adapt)
shutil.copyfile(native/'FiniteRules.lean',source/'FiniteRules.lean')
compile_('FiniteRules');compile_('CanonicalAdapter')
fresh('bridge-import',['CanonicalAdapter'],['W386Bridge.forParent',*[f'W386Bridge.forCase{k}' for k in (1,2,3)]])
if adapter_only:
    dump(out/'adapter-verification.json',dict(verdict='kernel_verified_canonical_adapter',compiler=version,
         canonical=git(canonical,'rev-parse','HEAD'),formal=git(formal,'rev-parse','HEAD'),
         adapter_sha256=digest(source/'CanonicalAdapter.lean'),source_sha256=digest(packet/'RegisteredBridge.lean'),
         audit=json.loads((logs/'bridge-import-axioms.json').read_text())))
    sys.exit(0)
def solve_case(i):
    manifest=generate(i,source)
    for key in manifest['modules']:
        assert digest(source/(key+'.lean'))==manifest['modules'][key]['sha256']
        compile_(key)
    symbols=[f'W386Case{i}.unsat',f'W386Case{i}Geometry.finiteOutcome',f'W386Case{i}.solved']
    fresh(f'fresh-case{i}',[f'Case{i}Conclusion'],symbols)
with ThreadPoolExecutor(2) as ex:
    list(ex.map(solve_case,(3,2,1)))
parent_ns,leaf=TARGET.rsplit('.H',1)
parent_type='OMA.R_'+parent_ns.replace('.','_')+'.H'+leaf
endname='W386Parent.solved'
source_text=''.join(f'import Case{k}Conclusion\n' for k in (1,2,3))+f'\ntheorem {endname} : {parent_type} :=\n  OMA.R_'+(TARGET+'.R1').replace('.','_')+'.main W386Case1.solved W386Case2.solved W386Case3.solved\n'
(source/'CompleteParent.lean').write_text(source_text)
compile_('CompleteParent')
fresh('fresh-parent',['CompleteParent'],[endname])
dump(out/'verification.json',dict(verdict='kernel_verified_research',compiler=version,target=TARGET,
     canonical=git(canonical,'rev-parse','HEAD'),formal=git(formal,'rev-parse','HEAD'),
     source_commit=git(packet,'rev-parse','HEAD'),ancestor_blobs=canon_pins,packages=pins,
     research_statement=endname,source_sha256={p.name:digest(p) for p in sorted(source.glob('*.lean'))}))
