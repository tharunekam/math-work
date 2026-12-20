from pathlib import Path
import hashlib
import importlib.util
import json
import subprocess
import sys
import tarfile
import io
import time
root=Path(__file__).resolve().parent
repo=root.parent/'landing-52021/stock.git'
stage=Path('/tmp/w18-durable-checkout-cache/registry-52181')
stage.mkdir(parents=True,exist_ok=True)
head='804b5f8d23a015d985706d2828dfc9db0bffccec'
def git(*args):
 return subprocess.check_output(['git','-C',str(repo),*args])
assert git('rev-parse','refs/heads/a359795-landing').decode().strip()==head
tests=[f for f in git('ls-tree','-r','--name-only',head,'tests').decode().splitlines() if f.startswith('tests/test_oma_publish') and f.endswith('.py')]
manifest=json.loads(git('show',head+':verification/oma-publication/ready.json'))
needed=['verification/oma-publication/ready.json','verification/oma-publication/dependency-retries.json','verification/oma-publication/green14-gap112-47441142059']
needed += [row[k] for row in manifest['files'] for k in ['source','receipt']]
if not (stage/'.git').exists():
 subprocess.run(['git','init','-q',str(stage)],check=True)
 (stage/'.git/objects/info/alternates').write_text(str(repo/'objects')+'\n')
 subprocess.run(['git','-C',str(stage),'update-ref','HEAD',head],check=True)
paths=[*needed,'tools/oma_publish.py','tools/agent_claims.py','verification/oma-recovery-20261203',*tests]
data=git('archive','--format=tar',head,'--',*paths)
with tarfile.open(fileobj=io.BytesIO(data)) as tar:tar.extractall(stage,filter='data')
mod=importlib.util.spec_from_file_location('oma_verify_registry',stage/'tools/oma_publish.py')
pub=importlib.util.module_from_spec(mod);mod.loader.exec_module(pub)
rows=list(pub.archived_ready(repo,head))
assert len(rows)==len({r['path'] for r in rows})==147
retired='reductions/oeis-a359795.R1.H2.R3.H1.R1.lean'
groupings={tuple(r['paired_paths']) for r in rows if 'paired_paths' in r}
children=[(r['path'],r.get('paired_paths')) for r in rows if r.get('prerequisite_path')==retired]
assert all(r['path']!=retired for r in rows) and len(children)==0 and len(groupings)==24
assert all(retired not in t for t in groupings)
cmd=[sys.executable,'-m','unittest','discover','-s','tests','-p','test_oma_publish*.py','-v']
result=subprocess.run(cmd,cwd=stage,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(root/'publisher-tests.log').write_bytes(result.stdout)
result.check_returncode()
receipt={'commit':head,'registry_blob':git('rev-parse',head+':'+pub.READY).decode().strip(),'loader_blob':git('rev-parse',head+':tools/oma_publish.py').decode().strip(),'archive_command':'list(oma_publish.archived_ready(repo, head))','registered':len(rows),'distinct_groups_and_pairs':len(groupings),'direct_children':children,'test_command':cmd,'test_files':tests,'exit':result.returncode,'stdout_tail':result.stdout.decode().splitlines()[-4:],'full_test_output_sha256':hashlib.sha256(result.stdout).hexdigest()}
(root/'intake-verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)
