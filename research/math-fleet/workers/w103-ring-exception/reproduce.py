"""Build the pure full-ring bound and order-nine construction from the complete SHA-bound sources."""
from pathlib import Path
from hashlib import sha256
import json,os,re,shutil,subprocess,sys,tempfile
here=Path(__file__).resolve().parent
fallback=here.parents[3]/'checker-runtime/lean/bin/lean'
lean=os.environ.get('LEAN') or (str(fallback) if fallback.is_file() else shutil.which('lean') or 'lean')
compiler=subprocess.check_output([lean,'--version'],text=True).strip()
assert 'version 4.33.1' in compiler and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in compiler
manifest=json.loads((here/'pure-sources.json').read_text())
roots=[here,here.parent,here.parent/'sharp',here.parent/'boundary',here.parent/'sharp/hosted',
       here.parent/'w103-ring-sharp',here.parent/'w103-ring-boundary',here.parent/'w103-ring-obstruction']
h=lambda p:sha256(p.read_bytes()).hexdigest()
result={'compiler':compiler,'objects':{},'source_hashes':{},'fresh_import':None}
with tempfile.TemporaryDirectory(prefix='verify-ring-nine-') as tmp:
 build=Path(tmp);env={**os.environ,'LEAN_PATH':str(build)}
 allnames=[]
 for name,info in manifest.items():
  src=next((r/(name+'.lean') for r in roots if (r/(name+'.lean')).is_file() and h(r/(name+'.lean'))==info['sha256']),None)
  assert src is not None,name
  path=build/src.name;shutil.copyfile(src,path)
  obj=build/(name+'.olean')
  cmd=subprocess.run([lean,'-j1','-o',str(obj),path.name],cwd=build,env=env,capture_output=True,text=True)
  if cmd.returncode:print(cmd.stdout+cmd.stderr,file=sys.stderr,flush=True);raise SystemExit(1)
  assert obj.stat().st_size>0 and 'sorryAx' not in cmd.stdout and "declaration uses 'sorry'" not in cmd.stdout
  result['objects'][name]=h(obj);result['source_hashes'][name]=h(path);allnames+=info['theorems']
 imports=''.join(f'import {name}\n' for name in manifest)
 probe=imports+''.join(f'#print axioms {name}\n' for name in allnames)
 fresh=subprocess.run([lean,'-j1','--stdin'],cwd=build,env=env,input=probe,capture_output=True,text=True,check=True).stdout
 parsed={n:sorted(s.strip() for s in values.split(',') if s.strip()) for n,values in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",fresh)}
 assert len(parsed)==len(allnames) and set(parsed)==set(allnames)
 assert all(set(values)<={'propext','Classical.choice','Quot.sound'} for values in parsed.values())
 result['fresh_import']=parsed
print(json.dumps(result,indent=2))
