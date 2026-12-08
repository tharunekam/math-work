"""Compile generated Lucas modules, every original Fibonacci-index case, and the root theorem."""
import hashlib,json,os,runpy,shutil,subprocess,time
from pathlib import Path
root=Path.cwd();formal=root/'formal';proof=root/'proofs';out=root/'result';out.mkdir()
assert subprocess.check_output(['git','-C',str(proof),'rev-parse','HEAD'],text=True).strip()==os.environ['SOURCE_PIN']
assert subprocess.check_output(['git','-C',str(formal),'rev-parse','HEAD'],text=True).strip()=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
loader=root/'native-loader'/'research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py'
assert subprocess.check_output(['git','-C',str(root/'native-loader'),'hash-object',str(loader)],text=True).strip()=='8c0b8fb00eb8392100d37c716d3695d96b1bbb6f'
api=runpy.run_path(str(loader));api['TEMP'].mkdir(exist_ok=True);lean=api['toolchain']();lake=lean.parent/'lake.exe'
os.environ['PATH']=str(lean.parent)+os.pathsep+os.environ['PATH']
version=subprocess.check_output([lean,'--version'],text=True).strip();assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
with (out/'cache.log').open('wb') as log:subprocess.run([lake,'exe','cache','get'],cwd=formal,stdout=log,stderr=subprocess.STDOUT,check=True)
assert subprocess.check_output(['git','-C',str(formal/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()=='0df444a360eaa60ab8c11dca51a86af692955474'

from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
source=proof/'research/math-fleet/workers/w47/runs/a154258/analysis/prime-matching-census/contiguous-prime-square-roots/first-root-lean'
generated=root/'four-generated'
subprocess.run(['node',str(source/'generate.cjs'),str(generated)],check=True)
assert len(json.loads((generated/'manifest.json').read_text()))==133
core=proof/'research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/KernelPratt.lean'
shutil.copyfile(core,generated/'KernelPratt.lean')
entries=[dict(name='KernelPratt',deps=[],decls=['A154258.KernelPratt.prime_of_checked'])]+json.loads((generated/'manifest.json').read_text())
obj=formal/'.lake/build/lib/lean';obj.mkdir(exist_ok=True,parents=True)
def build(rec):
    name=rec['name'];leanfile=name+'.lean';file=generated/leanfile;dest=formal/leanfile;shutil.copyfile(file,dest)
    target=obj/(name+'.olean');cmd=[str(lake),'env','lean','-DwarningAsError=true','-o',str(target),leanfile]
    t=time.monotonic();p=subprocess.run(cmd,cwd=formal,capture_output=True,timeout=4200)
    receipt=dict(command=cmd,lean=version,formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',source_commit=os.environ['SOURCE_PIN'],source_sha256=hashlib.sha256(file.read_bytes()).hexdigest(),seconds=time.monotonic()-t,exit=p.returncode,stdout=p.stdout.decode(errors='replace'),stderr=p.stderr.decode(errors='replace'),run=os.environ['GITHUB_RUN_ID'])
    log=out/(name+'.json');log.write_text(json.dumps(receipt,indent=2),encoding='utf-8')
    if p.returncode: raise RuntimeError(name+'\\n'+receipt['stdout']+'\\n'+receipt['stderr'])
    receipt['decls']={n:api['axioms'](receipt['stdout'],n) for n in rec['decls']};receipt['olean_sha256']=hashlib.sha256(target.read_bytes()).hexdigest()
    log.write_text(json.dumps(receipt,indent=2),encoding='utf-8');print(name,receipt['seconds'],flush=True)
    return name
pending={e['name']:e for e in entries};done={'Mathlib'};running={}
with ThreadPoolExecutor(max_workers=3) as pool:
    while pending or running:
        for name,e in list(pending.items()):
            if len(running)>=3:break
            if set(e['deps'])<=done:
                running[pool.submit(build,e)]=name;del pending[name]
        if not running:raise ValueError('unresolved module dependencies '+str(pending.keys()))
        finished,_=wait(running,return_when=FIRST_COMPLETED)
        for fut in finished:
            name=running.pop(fut);assert fut.result()==name;done.add(name)
assert 'FourRoot' in done
