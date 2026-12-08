"""Compile exact prime proofs, the algebraic Fibonacci identity, and all three unbounded lines."""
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
paths=['research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/KernelPratt.lean']+['research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/shared-144-displacement/'+x+'.lean' for x in ['Cross999763Root','Cross999763Residual','SharedQuadraticResidual','FourthQuadraticLine']]
decls=[['A154258.KernelPratt.prime_of_checked'],['A154258.Cross999763Root.certified'],['A154258.Cross999763Residual.certified'],
       ['A154258.SharedQuadraticResidual.squared_gap','A154258.SharedQuadraticResidual.complete_lines','A154258.SharedQuadraticResidual.explicitly_prime_cross'],['A154258.SharedQuadraticResidual.fourth_line','A154258.SharedQuadraticResidual.two_exceptional_offsets','A154258.SharedQuadraticResidual.full_four_lines_at_999763']]
def save(path,data):path.write_bytes((json.dumps(data,indent=2)+'\n').encode())
obj=formal/'.lake/build/lib/lean';obj.mkdir(exist_ok=True,parents=True)
for source,names in zip(paths,decls):
    file=proof/source;dest=formal/file.name;shutil.copyfile(file,dest)
    path=obj/(dest.stem+'.olean');cmd=[str(lake),'env','lean','-DwarningAsError=true','-o',str(path),dest.name]
    start=time.monotonic();proc=subprocess.run(cmd,cwd=formal,capture_output=True,timeout=5000)
    rec=dict(command=cmd,cwd=str(formal),lean=version,formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',source_commit=os.environ['SOURCE_PIN'],
             source_sha256=hashlib.sha256(file.read_bytes()).hexdigest(),seconds=time.monotonic()-start,exit=proc.returncode,
             stdout=proc.stdout.decode(errors='replace'),stderr=proc.stderr.decode(errors='replace'),run=os.environ['GITHUB_RUN_ID'])
    save(out/(dest.stem+'.json'),rec)
    if proc.returncode:raise RuntimeError(rec['stdout']+'\n'+rec['stderr'])
    rec['declarations']={n:api['axioms'](rec['stdout'],n) for n in names}
    rec['olean_sha256']=hashlib.sha256(path.read_bytes()).hexdigest();save(out/(dest.stem+'.json'),rec)
    print(dest.name,rec['declarations'],flush=True)
