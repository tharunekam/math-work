"""Create a pushable one-file Git bundle from the registered source on the exact upstream base."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
BASE='e49b333098e13e030562f10232bcdb2367e9a9f8'
BRANCH='batch/erdos128-vega13-light-part-001-e44c8466ba30'
ROOT='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1'
PATH='reductions/'+ROOT+'.R1.lean'
BLOB='5faaf8931f07309f938fdb2b4502770e2bfb41fe'
SOURCE='cf381178b133020fdce0be5f525184378f48ab8f4d56b0824d93d2d967b299ab'
EXPECTED_TREE='9fd183e0d1debd7b3d143c9d9284171063893148'
PARENT='reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.lean'
PARENT_BLOB='053241fe29e533a5514c7462bfdb8b9093c7a82e'
FORK_HEAD='6ebe27797618dc81873f5510f80019211833218c'
def git(repo,*args,data=None,env=None):
    return subprocess.check_output(['git','-C',str(repo),*args],input=data,env=env,timeout=300)
def digest(b):return hashlib.sha256(b).hexdigest()
def add(repo,old,name,description,replace=False):
    entries={r.split(b'\t',1)[1]:r.split(b'\t',1)[0] for r in git(repo,'ls-tree','-z',old).split(b'\0') if r}
    key=name.encode()
    assert (key in entries)==replace
    entries[key]=description.encode()
    content=b''.join(head+b'\t'+n+b'\0' for n,head in sorted(entries.items()))
    return git(repo,'mktree','-z','--missing',data=content).decode().strip()
def main(repo,source,out):
    out=out.resolve();out.mkdir(exist_ok=True,parents=True)
    raw=source.read_bytes();assert digest(raw)==SOURCE and len(raw)==7848
    git(repo,'fetch','--quiet','--no-write-fetch-head','--no-tags','--filter=blob:none','--depth=1','upstream',BASE)
    assert git(repo,'rev-parse',BASE+':'+PARENT).strip().decode()==PARENT_BLOB
    before=git(repo,'rev-parse',BASE+'^{tree}').decode().strip()
    prior=git(repo,'rev-parse',BASE+':reductions').decode().strip()
    assert git(repo,'hash-object','-w','--stdin',data=raw).strip().decode()==BLOB
    reductions=add(repo,prior,PATH.split('/')[1],'100644 blob '+BLOB)
    tree=add(repo,before,'reductions','040000 tree '+reductions,True)
    assert tree==EXPECTED_TREE
    git(repo,'fetch','--no-tags','--no-write-fetch-head','--depth=2','--filter=blob:none',
        'https://github.com/tharunekam/open-math-agents.git',FORK_HEAD)
    commit=FORK_HEAD
    assert git(repo,'rev-parse',commit+'^{tree}').decode().strip()==tree
    parents=[line[7:] for line in git(repo,'cat-file','commit',commit).decode().split('\n\n',1)[0].splitlines() if line.startswith('parent ')]
    assert parents==[BASE]
    assert git(repo,'diff','--name-only','--no-renames',BASE,commit).decode().splitlines()==[PATH]
    assert git(repo,'show',commit+':'+PATH)==raw
    ref='refs/heads/'+BRANCH;git(repo,'update-ref',ref,commit)
    bundle=out/'part-001.bundle'
    if bundle.exists(): bundle.unlink()
    git(repo,'-c','pack.threads=1','bundle','create',str(bundle),ref,'^'+BASE)
    verified=git(repo,'bundle','verify',str(bundle)).decode()
    assert git(repo,'bundle','list-heads',str(bundle)).decode().strip()==commit+' '+ref
    result={'worker':'w113','scope':'the independently verified, four-way root reduction for the pentagon-light Vega13 step',
        'branch':BRANCH,'prerequisite_path':PARENT,'prerequisite_blob':PARENT_BLOB,'base':BASE,'commit':commit,
        'tree':tree,'reductions_tree':reductions,'only_changed_path':PATH,'source_bytes':len(raw),'source_sha256':SOURCE,
        'git_blob':BLOB,'bundle_sha256':digest(bundle.read_bytes()),'bundle_bytes':bundle.stat().st_size,
        'bundle_ref':ref,'verification':verified,'original_check_run':47495300516,'original_check_zip_id':15922702565,
        'original_check_zip_sha256':'a808cb76393237ce71f1cc812cd4e13e6fb627c28b9b7bb2df0a061157420809',
        'clean_fork_lean_run':47511778527,'clean_fork_lean_verdict':'pending','upstream_submission':'not recorded'}
    (out/'bundle-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('repo',type=Path);a.add_argument('source',type=Path);a.add_argument('output',type=Path)
    q=a.parse_args();main(q.repo,q.source,q.output)
