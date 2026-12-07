"""Read proof-dependency ranges from the exact accepted original 50-module Windows build."""
from pathlib import Path
from hashlib import sha1,sha256
from urllib.request import Request,urlopen
from zipfile import ZipFile
import os,json,subprocess,runpy
root=Path.cwd();result=root/'result';result.mkdir(exist_ok=True);area=Path(__file__).resolve().parent
def save(n,v):(result/n).write_text(json.dumps(v,indent=2)+'\n',encoding='utf-8')
def git(repo,*args):return subprocess.check_output(['git','-C',str(repo),*args]).decode().strip()
assert git(root/'formal','rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
original=result/'original.zip'
url='https://nightly.link/tharunekam/math-work/actions/artifacts/16023962440.zip'
with urlopen(Request(url,headers={'User-Agent':'W843 exact source dependency audit'}),timeout=90)as r:
 with original.open('wb')as f:
  while data:=r.read(1<<20):f.write(data)
digest=sha256(original.read_bytes()).hexdigest()
assert original.stat().st_size==30661395 and digest=='a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee'
objects=root/'original-objects'
objects.mkdir()
with ZipFile(original)as z:
 assert z.testzip() is None
 meta=json.loads(z.read('kernel.json'));assert meta['exit']==0 and len(meta['modules'])==50
 for m in meta['modules']:
  obj='objects/'+m['name'].replace('.','/')+'.olean'
  assert m['exit']==0 and sha256(z.read(obj)).hexdigest()==m['object_sha256']
  assert sha256(z.read(m['name']+'.log')).hexdigest()==m['stdout_sha256']
 for n in z.namelist():
  if n.startswith('objects/') and not n.endswith('/'):
   dest=objects/n.removeprefix('objects/');assert '..' not in Path(n).parts;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(z.read(n))
 save('original-provenance.json',{'archive':digest,'artifact':16023962440,'run':47722743205,'worker':meta['worker'],'lean':meta['lean'],'verified_objects':len(meta['modules'])})
original.unlink()
loader=root/'native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py'
raw=loader.read_bytes()
assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='8c0b8fb00eb8392100d37c716d3695d96b1bbb6f'
d=runpy.run_path(str(loader));d['TEMP'].mkdir(exist_ok=True);lean=d['toolchain']();lake=lean.parent/'lake.exe'
env={**os.environ,'PATH':str(lean.parent)+os.pathsep+os.environ['PATH'],'PYTHONUTF8':'1','LEAN_PATH':str(objects)}
version=subprocess.check_output([lean,'--version'],text=True,encoding='utf-8',env=env)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
with (result/'cache.log').open('wb')as log:
 subprocess.run([lake,'exe','cache','get'],cwd=root/'formal',env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
assert git(root/'formal/.lake/packages/mathlib','rev-parse','HEAD')=='0df444a360eaa60ab8c11dca51a86af692955474'
source=area/'SourceClosure.lean';assert source.read_bytes().startswith(b'module\nimport Lean\n')
command=[str(lake),'env',str(lean),'-j1',str(source)]
with (result/'closure.stdout').open('wb')as log,(result/'closure.stderr').open('wb')as err:
 run=subprocess.run(command,cwd=root/'formal',env=env,stdout=log,stderr=err)
lines=(result/'closure.stdout').read_text(encoding='utf-8').splitlines()
parsed=[json.loads(s.removeprefix('W843-CLOSURE '))for s in lines if s.startswith('W843-CLOSURE ')]
assert len({r['name']for r in parsed})==len(parsed)
found={r['name']for r in parsed};roots={'Fleet687.ClassicalGap.registered_gap','Fleet687.ClassicalGap.registered_mass'}
bad=[r for r in parsed if r['kind']=='axiom'];missing=[r for r in parsed if not r['span']]
save('closure.json',{'exit':run.returncode,'command':command,'lean':version,'source_sha256':sha256(source.read_bytes()).hexdigest(),'constants':len(parsed),'all_roots':roots<=found,'unreported_dependencies':sorted({d for r in parsed for d in r['dependencies']}-found),'axioms':bad,'missing_ranges':missing,'declarations':parsed})
print('exit',run.returncode,'constants',len(parsed),'roots',roots<=found,'missing',len(missing),flush=True)
assert run.returncode==0 and roots<=found and not bad
