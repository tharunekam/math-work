"""Replay the complete 50-module analytic proof from its byte-exact, compact source archive."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import json,os,re,subprocess,sys,time
area=Path(__file__).resolve().parent;formal=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
sources=out/'sources';objects=out/'objects';out.mkdir(parents=True,exist_ok=True);sources.mkdir(exist_ok=True);objects.mkdir(exist_ok=True)
def git(path):return subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD']).decode().strip()
assert git(formal)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert git(formal/'.lake/packages/mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
pins=json.loads((area/'source-identities.json').read_bytes())
original=json.loads((area/'original-kernel.json').read_bytes())
with ZipFile(area/'full-sources.zip')as z:
 assert z.testzip() is None
 for name,row in pins['modules'].items():
  raw=z.read(row['path']);assert sha256(raw).hexdigest()==row['sha256'] and len(raw)==row['bytes']
  dest=sources/row['path'];dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
version=subprocess.check_output(['lake','env','lean','--version'],cwd=formal).decode().strip()
assert 'version 4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
with (out/'formal.log').open('wb')as log:
 subprocess.run(['lake','build','FormalConjectures/ErdosProblems/687.lean'],cwd=formal,stdout=log,stderr=subprocess.STDOUT,check=True)
environment={**os.environ,'LEAN_PATH':str(objects)+os.pathsep+os.environ.get('LEAN_PATH','')}
reports=[];axioms={};allowed={'propext','Classical.choice','Quot.sound'}
for row in original['modules']:
 name=row['name'];entry=pins['modules'][name];source=sources/entry['path'];obj=objects/(name.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
 command=['lake','env','lean','-j1','--root='+str(sources),'-o',str(obj)]
 if row['warnings']==0:command+=['-DwarningAsError=true']
 command+=[str(source)]
 start=time.monotonic()
 process=subprocess.run(command,cwd=formal,env=environment,capture_output=True)
 (out/(name+'.stdout')).write_bytes(process.stdout);(out/(name+'.stderr')).write_bytes(process.stderr)
 text=process.stdout.decode('utf-8')
 record={'name':name,'source_sha256':entry['sha256'],'command':command,'exit':process.returncode,'seconds':time.monotonic()-start,'stdout_sha256':sha256(process.stdout).hexdigest(),'stderr_sha256':sha256(process.stderr).hexdigest()}
 if obj.exists():record['object_sha256']=sha256(obj.read_bytes()).hexdigest()
 reports.append(record)
 for decl,dep in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text):
  found=re.findall(r'[A-Za-z_][A-Za-z_0-9.]*',dep);assert set(found)<=allowed,decl;axioms[decl]=found
 (out/'replay.json').write_text(json.dumps({'lean':version,'modules':reports,'axioms':axioms},indent=2)+'\n')
 print(name,process.returncode,round(record['seconds'],2),flush=True)
 assert process.returncode==0 and obj.is_file() and 'sorryAx' not in text and not process.stderr
assert set(original['axioms'])<=axioms.keys()
for n,a in original['axioms'].items():assert set(a)==set(axioms[n]),n
(out/'COMPLETE.json').write_text(json.dumps({'modules':50,'source_archive_sha256':sha256((area/'full-sources.zip').read_bytes()).hexdigest(),'lean':version,'original_run':47722743205,'axioms':axioms},indent=2)+'\n')
