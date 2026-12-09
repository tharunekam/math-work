"""Reconstruct both source blobs and the exact commit in an independent object store."""
from pathlib import Path
import subprocess,hashlib,json
d=Path(__file__).resolve().parent
proof=d/'bundle-proof.git';candidate=d/'candidate.bundle';base=json.loads((d/'named-fork.json').read_text())
def git(loc,*args,input=None):
    return subprocess.check_output(['git','-C',str(loc),*args],input=input,stderr=subprocess.PIPE)
subprocess.run(['git','init','--bare','-q',str(proof)],check=True)
commit=base['base']
src=d/'canonical'
expected={commit:'commit'}
for spec in ('^{tree}',':proofs',':reductions'):
    expected[git(src,'rev-parse',commit+spec).decode().strip()]='tree'
for h,t in expected.items():
    raw=git(src,'cat-file',t,h)
    actual=git(proof,'hash-object','-w','-t',t,'--stdin',input=raw).decode().strip()
    assert h==actual
(proof/'shallow').write_text(commit+'\n')
git(proof,'update-ref','refs/heads/upstream-base',commit)
before=subprocess.run(['git','-C',str(proof),'cat-file','-e',base['head']],capture_output=True)
assert before.returncode != 0
verify=git(proof,'bundle','verify',str(candidate)).decode()
res=git(proof,'bundle','unbundle',str(candidate)).decode()
assert git(proof,'rev-parse',base['head']+'^').decode().strip()==commit
files={}
for path,digest in base['sha256'].items():
    data=git(proof,'show',base['head']+':'+path)
    calc=hashlib.sha256(data).hexdigest();assert calc==digest
    files[path]=dict(sha256=calc,blob=git(proof,'rev-parse',base['head']+':'+path).decode().strip())
report=dict(session='sess-20261209-0345-5911',verification='Independent object store seeded only with the upstream base commit and three baseline tree objects. No candidate objects, alternates or network fetches.',upstream=commit,head=base['head'],initial_objects=expected,verify=verify,unbundle=res,files=files)
(d/'results/bundle-restore.json').write_text(json.dumps(report,indent=2)+'\n')
print(base['head'],len(files))
