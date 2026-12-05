from pathlib import Path
from datetime import datetime,timezone
from hashlib import sha256
import json,os,shutil,subprocess
p=Path(__file__).resolve().parent;src='/dev/shm/w116-native-refresh';db=Path(src);db.mkdir(exist_ok=True);files=json.load(open(p/'expected.json'))
want='f1ea29bd9d08a01ecd6185dd716a04d2b9cc218a';head='37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8';old='bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5'
env=dict(os.environ,GIT_AUTHOR_NAME='Math Fleet W116',GIT_COMMITTER_NAME='Math Fleet W116',GIT_AUTHOR_EMAIL='w116@math-fleet.invalid',GIT_COMMITTER_EMAIL='w116@math-fleet.invalid',GIT_AUTHOR_DATE='2026-12-05T16:32:00Z',GIT_COMMITTER_DATE='2026-12-05T16:32:00Z')
def git(*args,data=None):
 r=subprocess.run(['git','-C',str(db),*args],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,timeout=150)
 if r.returncode:raise RuntimeError((args,r.stderr[-650:]))
 return r.stdout
git('init','-q');git('config','gc.auto','0')
if not git('remote').strip():git('remote','add','origin','https://github.com/tharunekam/open-math-agents.git')
git('fetch','--quiet','--depth=2','--filter=blob:none','--no-tags','origin',want,head)
assert git('show','-s','--format=%P',head).decode().strip()==old
assert set(git('diff','--name-only',old,head).decode().splitlines())==set(files)
prefix=next(iter(files)).split('/')[1].split('.')
ancestor_names=['reductions/'+'.'.join(prefix[:i+1])+'.lean' for i,k in enumerate(prefix[:-3]) if k.startswith('R') and k[1:].isdigit()]
check_inputs=['tools','data/catalog.json','data/placeholders.json','data/extra.json','data/extra2.json','data/extra3.json.gz',*ancestor_names,*files]
git('sparse-checkout','init','--no-cone');git('sparse-checkout','set','--no-cone','--stdin',data=('\n'.join('/'+x for x in check_inputs)+'\n').encode())
git('checkout','--detach','-q',want)
for f,h in files.items():
 dest=db/f;assert not dest.exists(),f
 b=git('show',head+':'+f);assert sha256(b).hexdigest()==h;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(b)
git('add','--sparse','--',*files)
git('commit','-qm','Erdos107: solve the two-positive-sign case with four exhaustive proofs')
current=git('rev-parse','HEAD').decode().strip();tree=git('rev-parse','HEAD^{tree}').decode().strip()
assert git('show','-s','--format=%P','HEAD').decode().strip()==want and set(git('diff','--name-only',want,'HEAD').decode().splitlines())==set(files)
git('update-ref','refs/heads/w116-checked-catalog',current)
bundle=p/'five-files.bundle';git('bundle','create',str(bundle),'w116-checked-catalog','^'+want);git('bundle','verify',str(bundle))
result={'base':want,'original_head':head,'clean_commit':current,'clean_tree':tree,'bundle_sha256':sha256(bundle.read_bytes()).hexdigest(),'files':files,'lint':{}}
for f in files:
 r=subprocess.run(['python','-I','tools/lint.py',f,'data/catalog.json'],cwd=db,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=90)
 result['lint'][f]={'exit':r.returncode,'stdout':r.stdout.decode()};assert r.returncode==0,(f,r.stdout[-600:])
result['checked_at']=datetime.now(timezone.utc).isoformat();(p/'clean-native-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(current,tree,len(files),bundle.stat().st_size,result['bundle_sha256'])
