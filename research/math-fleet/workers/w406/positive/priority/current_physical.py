"""Project genuine canonical tree objects to the Erdős 1052 dependency family."""
import argparse
from pathlib import Path
import datetime
import json
import os
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('revision')
parser.add_argument('worker_target')
args = parser.parse_args()
root = Path(__file__).resolve().parent
repo = root / 'physical-origin.git'
root_cache = root.parent / 'native-upstream/.git/objects'
def run(argv, **kwargs):
    proc=subprocess.run(argv,text=True,capture_output=True,timeout=130,env={**os.environ,'GIT_TERMINAL_PROMPT':'0'},**kwargs)
    if proc.returncode: raise RuntimeError(str(argv[:5])+proc.stderr[-1500:])
    return proc.stdout.strip()
if not repo.exists():
    run(['git','init','--bare',str(repo)])
def git(*args):
    return run(['git','--git-dir='+str(repo),*args])

if 'origin' not in git('remote').splitlines():
    git('remote','add','origin','https://github.com/lefttosolve2/open-math-agents.git')
git('config','remote.origin.promisor','true')
git('config','remote.origin.partialclonefilter','tree:0')
if args.revision=="main":
    announced=git('ls-remote','origin','refs/heads/main').split()[0]
    git('-c','fetch.negotiationAlgorithm=noop','fetch','--no-tags','--filter=tree:0','--depth=1','origin','refs/heads/main')
    args.revision=git('rev-parse','FETCH_HEAD')
    print("advertised",announced,"fetched",args.revision,flush=True)
else:
    git('-c','fetch.negotiationAlgorithm=noop','fetch','--no-tags','--filter=tree:0','--depth=1','origin',args.revision)
    assert git('rev-parse','FETCH_HEAD')==args.revision
if root_cache.is_dir():
    (repo/'objects/info/alternates').write_text(str(root_cache)+'\n')
selected={};counts={};trees={}
for directory in ('proofs','reductions'):
    tree=git('rev-parse',args.revision+':'+directory)
    trees[directory]=tree
    names=git('ls-tree',tree).splitlines()
    counts[directory]=len(names)
    for ln in names:
        head,name=ln.split('\t',1)
        if name.startswith('Erdos1052.'):
            selected[directory+'/'+name]=head.split()[2]
p=args.worker_target
tokens=p.split('.')
scoped={name:blob for name,blob in selected.items() if name.split('/')[-1].startswith(p+'.')}
ancestors={'.'.join(tokens[:i]):{
    'proof':selected.get('proofs/'+'.'.join(tokens[:i])+'.lean'),
    'reductions':{k:v for k,v in selected.items() if k.startswith('reductions/'+'.'.join(tokens[:i])+'.R') and k[len('reductions/'+'.'.join(tokens[:i])+'.R'):-5].isdigit()}
} for i in range(2,len(tokens)+1,2)}
out={'canonical':args.revision,'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
     'physical_directory_trees':trees,'full_directory_entry_counts':counts,'all_Erdos1052_entries':selected,
     'exact_finite43_and_descendants':scoped,'original_ancestor_entries':ancestors}
dest=root/('physical-'+args.revision[:10]+'.json')
dest.write_text(json.dumps(out,indent=2)+'\n')
print({'canonical':args.revision,'trees':trees,'counts':counts,'entries':len(selected),'scope':scoped,'saved':str(dest)},flush=True)
