from pathlib import Path
import os, sys, json, subprocess, hashlib, importlib.util, shutil
root=Path(__file__).resolve().parent
host=Path('/tmp/w18-durable-checkout-cache/work-git')
old=Path('/tmp/w632-two-landings-nlxc_5sr')
stage=Path('/tmp/w18-durable-checkout-cache/verified-145')
stage.mkdir(parents=True,exist_ok=True)
head='8fca7a7635caaee53200cb8569437ccebeb27509'
base='208210f0fe92862a1608f8eec4992b27f065dd64'
def git(r,*a):return subprocess.check_output(['git','-C',str(r),*a])
assert git(host,'rev-parse',head+'^{tree}').decode().strip()=='ee95d04e51da87b2c97bf96732a68cda597e7958'
oldgit=Path(git(old,'rev-parse','--absolute-git-dir').decode().strip())
if not (stage/'.git').exists():
 subprocess.run(['git','init','-q',str(stage)],check=True)
(stage/'.git/objects/info/alternates').write_text(str(host/'objects')+'\n'+str(oldgit/'objects')+'\n')
git(stage,'update-ref','HEAD',head)
for name in ['tools','tests','verification']:
 target=stage/name
 if not target.exists():
  shutil.copytree(old/name,target,copy_function=os.link,symlinks=True,ignore=shutil.ignore_patterns('__pycache__'))
for path in ['verification/oma-publication/ready.json','verification/oma-publication/signed-landing-52181.json']:
 content=git(host,'show',head+':'+path)
 target=stage/path;temp=target.with_suffix('.new');temp.write_bytes(content);temp.replace(target)
 oid=git(stage,'hash-object',str(target)).decode().strip()
 assert oid==git(stage,'rev-parse',head+':'+path).decode().strip()
manifest=json.loads((stage/'verification/oma-publication/ready.json').read_bytes())
tests=sorted(p for p in (stage/'tests').glob('test_oma_publish*.py'));assert len(tests)==6
for file in [*tests,stage/'tools/oma_publish.py',stage/'tools/agent_claims.py']:
 assert git(stage,'hash-object',str(file)).strip()==git(stage,'rev-parse',head+':'+str(file.relative_to(stage))).strip()
sp=importlib.util.spec_from_file_location('pub',stage/'tools/oma_publish.py');mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
assert (root/'check.py').exists()
rows=list(mod.archived_ready(stage,head))
assert len(rows)==len(set(r['path'] for r in rows))==145
retired='reductions/oeis-a359795.R1.H2.R3.H1.R1.lean'
assert all(r['path']!=retired and r.get('prerequisite_path')!=retired for r in rows)
assert [len(manifest[x]) for x in ['submission_groups','paired_submissions']]==[20,3]
cmd=[sys.executable,'-m','unittest','discover','-s','tests','-p','test_oma_publish*.py','-v']
result=subprocess.run(cmd,cwd=stage,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1'})
(root/'original-tests.log').write_bytes(result.stdout)
result.check_returncode();assert b'Ran 67 tests' in result.stdout and result.stdout.rstrip().endswith(b'OK')
receipt={'head':head,'base':base,'tree':git(stage,'rev-parse',head+'^{tree}').decode().strip(),'registry_blob':git(stage,'rev-parse',head+':'+mod.READY).decode().strip(),'loader_blob':git(stage,'rev-parse',head+':tools/oma_publish.py').decode().strip(),'source_rows':len(rows),'groups':20,'pairs':3,'original_test_files':[p.name for p in tests],'command':cmd,'exit':result.returncode,'stdout_tail':result.stdout.decode().splitlines()[-4:],'stdout_sha256':hashlib.sha256(result.stdout).hexdigest()}
(root/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt,flush=True)
