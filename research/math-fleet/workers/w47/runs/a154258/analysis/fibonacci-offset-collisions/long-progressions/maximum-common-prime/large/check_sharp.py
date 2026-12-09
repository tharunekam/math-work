"""Check the exact maximum length for all positive shifts and for each original common odd prime."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
for name in ['math-work','formal','analytic','out']:
    parser.add_argument('--'+name,type=Path,required=True)
parser.add_argument('--lean',default='lean')
args=parser.parse_args()
proof,formal,analytic,out=(p.resolve() for p in (args.math_work,args.formal,args.analytic,args.out))
out.mkdir(parents=True,exist_ok=True)
small=out/'small'
build=small/'modules'
receipts=out/'global-receipts'
receipts.mkdir(exist_ok=True)
def head(p):
    return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
assert head(formal)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert head(formal/'.lake/packages/mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
assert head(analytic)=='e9ec53b7e7948f57eb577fd27abc9534ad9312e2'
base=proof/'research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/long-progressions/maximum-common-prime'
large=base/'large'
modular=base/'modular-small'
remote=analytic/'research/math-fleet/workers/w9061593/runs/erdos138-regularity/lean'
version=subprocess.check_output([args.lean,'--version'],text=True).strip()
assert '4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
subprocess.run([sys.executable,str(modular/'check.py'),'--math-work',str(proof),'--formal',str(formal),'--out',str(small),'--lean',args.lean,'--grouped-rows'],check=True)
sr=json.loads((small/'summary.json').read_text())
assert sr['exit']==0 and sr['modules']==137
sources={p.stem:p for p in remote.glob('SevenProgression*.lean')}
sources.update({p.stem:p for p in (large/'analytic-fixes').glob('SevenProgression*.lean')})
sources.update({p.stem:p for p in large.glob('SevenGrid*.lean')})
sources.update({n:large/(n+'.lean') for n in ['MaximumPositiveProgression','MaximumOriginalProgression','OddInputSix','MaximumOddInputProgression']})
sources['SixInfiniteFamilies']=base/'SixInfiniteFamilies.lean'
generated=out/'generated-grid';generated.mkdir(exist_ok=True)
for phase in range(2):subprocess.run([sys.executable,str(large/'generate_grid.py'),str(generated),str(phase)],check=True)
sources.update({p.stem:p for p in generated.glob('SevenGridP*.lean')})
deps={}
def visit(n):
    if n in deps:return
    src=sources[n].read_text()
    names=re.findall(r'^(?:public )?import ([\w.]+)\s*$',src,re.M)
    deps[n]={k for k in names if k in sources}
    for k in names:
        if k not in sources and not k.startswith(('Mathlib.','Init','Std','Lean')):
            assert (build/(k+'.olean')).is_file(),(n,k)
    for k in deps[n]:visit(k)
visit('MaximumOddInputProgression')
assert {'SevenGridP0Complete','SevenGridP1Complete','SevenGridPositiveTransfer','SevenProgressionTwoPhase','SixInfiniteFamilies','MaximumPositiveProgression','MaximumOriginalProgression','OddInputSix'}<=set(deps)
for n in deps:shutil.copyfile(sources[n],build/(n+'.lean'))
pkg=formal/'.lake/packages'
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[build,formal/'.lake/build/lib/lean',*[p/'.lake/build/lib/lean' for p in sorted(pkg.iterdir()) if p.is_dir()]])))
axioms={'propext','Classical.choice','Quot.sound'}
done=[]
for n in TopologicalSorter({n:sorted(v) for n,v in sorted(deps.items())}).static_order():
    src=(build/(n+'.lean')).read_bytes()
    assert not re.search(rb'\b(sorry|admit|axiom|native_decide)\b',src)
    cmd=[args.lean,'-j1','-DwarningAsError=true','-o',n+'.olean',n+'.lean']
    result=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace')
    printed={name:[k.strip() for k in used.split(',') if k.strip()] for name,used in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",result.stdout,re.S)}
    receipt={'module':n,'source_commit':head(proof),'analytic_commit':head(analytic),'source_sha256':hashlib.sha256(src).hexdigest(),'lean':version,'command':cmd,'workdir':str(build),'exit':result.returncode,'stdout':result.stdout,'axioms':printed}
    (receipts/(n+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(n,result.returncode,flush=True)
    if result.returncode:sys.exit(result.stdout)
    for name in re.findall(r'^#print axioms\s+([\w.]+)\s*$',src.decode(),re.M):
        hits=[v for k,v in printed.items() if k==name or k.rsplit('.',1)[-1]==name]
        assert len(hits)==1 and set(hits[0])<=axioms,(n,name,hits)
    done.append(n)
summary={'source':head(proof),'formal_conjectures':head(formal),'mathlib':head(pkg/'mathlib'),'analytic':head(analytic),'lean':version,'small_modules':137,'global_modules':len(done),'total_modules':137+len(done),'global_target':'MaximumOddInputProgression','exit':0}
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary))
