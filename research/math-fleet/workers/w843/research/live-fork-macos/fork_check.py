from pathlib import Path
import json,hashlib,subprocess
root=Path.cwd();co=root/'canonical';result=root/'result';result.mkdir(exist_ok=True)
def git(*args): return subprocess.check_output(['git','-C',str(co),*args]).decode().strip()
source='reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean'
head='c4d7657dd68756f54901d321e0d3096f5e29885e';base='50a047f57401b59e5addf3c9c8a1c38434c6741a'
assert [git('rev-parse',x) for x in ['HEAD','HEAD^','HEAD^{tree}','HEAD:tools','HEAD:'+source]]==[head,base,'0e9d5448be8cb7a42319be416094b2b92ed92e13','5f0c7bc8fbc030c81301c9666ad0fbc5aed48e55','6ccecd1c61a7917f93f97794e4f4a866e74cff6b']
assert git('status','--porcelain')=='' and git('diff','--name-status',base,head)=='A\t'+source
raw=(co/source).read_bytes();assert len(raw)==8361 and hashlib.sha256(raw).hexdigest()=='7bc180ef7c9a51bdaa8c9cdb8df80011370f6d9c5b0dae8edbb66e15cc0e8490'
r=subprocess.run([__import__('sys').executable,'-X','utf8','-I','tools/lint.py',source,'data/catalog.json'],cwd=co,capture_output=True)
(result/'lint.stdout').write_bytes(r.stdout);(result/'lint.stderr').write_bytes(r.stderr)
checks=json.loads(r.stdout);assert r.returncode==0 and checks['ok'] and not checks['errors'] and not r.stderr
manifest={'base':base,'commit':head,'tree':git('rev-parse','HEAD^{tree}'),'files':{'Reduction':{'path':source,'git_blob':git('rev-parse','HEAD:'+source),'sha256':hashlib.sha256(raw).hexdigest(),'lint':checks}}}
(result/'clean-tree.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(head,base,source)
