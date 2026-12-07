"""Reproduce the four-file Erdős 138 stock check with an existing pinned Lean & Mathlib cache."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--project', required=True, type=Path, help='Dedicated writable formal-conjectures project, with its pinned Lake cache')
parser.add_argument('--bin', type=Path, help='Directory containing the exact Lean and Lake executables')
parser.add_argument('--results', required=True, type=Path, help='Fresh output directory for complete checker receipts')
parser.add_argument('--prepare-only', action='store_true', help='Verify the canonical tree, imports, and lint without a kernel run')
args=parser.parse_args()
base='856165de02f383c776609124d9bf952353f0223a'
tree='cd882f2634e30c9da2201c0c3c2c3ce98d2b565c'
source='cc450eccd2ed6c9449458a8dbdc55d5c05de492b'
formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
mathlib='0df444a360eaa60ab8c11dca51a86af692955474'
parent='reductions/Erdos138.erdos_138.variants.upper.R2.lean'
root='research/math-fleet/workers/w9061593/runs/erdos138-regularity/publication-options/existing-pr'
files={
'proofs/Erdos138.erdos_138.variants.upper.R2.H2.R1.H4.lean':'9f1aeb6fabd20d513ed4df55d1ac0ca78fbc0842',
'reductions/Erdos138.erdos_138.variants.upper.R2.H2.R1.lean':'8b86cfaada4250575c18bb502921ed79ab307858',
'proofs/Erdos138.erdos_138.variants.upper.R2.H2.R1.H1.lean':'50910431442fa47c2521a290a18c60cf9b357f02',
'proofs/Erdos138.erdos_138.variants.upper.R2.H2.R1.H3.lean':'688b5a04ca3f326c258c66fd3fe7814b554d219e',
}
results=args.results.resolve()
results.mkdir(parents=True,exist_ok=False)
project=args.project.resolve()
env=dict(os.environ)
if args.bin:
    env['PATH']=str(args.bin.resolve())+os.pathsep+env['PATH']
def command(args,cwd=None):
    return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()
def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
if not args.prepare_only:
    assert command(['git','rev-parse','HEAD'],project)==formal
    assert (project/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
    assert command(['git','rev-parse','HEAD'],project/'.lake/packages/mathlib')==mathlib
    version=command(['lean','--version'])
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    (results/'lean-version.txt').write_text(version+'\n')
    env['OMA_FC']=str(project)
    for name in ['OMA_FC_TEMPLATE','OMA_FC_SHARED_SOURCES','OMA_CHECK_GIT_SOURCE']:
        env.pop(name,None)
repo=Path(tempfile.mkdtemp(prefix='e138-official-candidate-'))
command(['git','init','-q'],repo)
command(['git','remote','add','origin','https://github.com/lefttosolve2/open-math-agents.git'],repo)
command(['git','sparse-checkout','init','--no-cone'],repo)
(repo/'.git/info/sparse-checkout').write_text('\n'.join(['/tools/','/data/*','!/data/*/','/'+parent,*('/'+p for p in files)])+'\n')
command(['git','fetch','--quiet','--filter=blob:none','--depth=1','origin',base],repo)
command(['git','checkout','-q','--detach',base],repo)
assert command(['git','rev-parse','HEAD:'+parent],repo)=='f6d591ff53fe0549f56226298e4c16884b015b44'
assert command(['git','rev-parse','HEAD:tools/check.sh'],repo)=='811104a5e4640936c6756b6af84cebb84c13f9bc'
def materialize(item):
    rel,expected=item
    assert not (repo/rel).exists()
    url='https://raw.githubusercontent.com/tharunekam/math-work/'+source+'/'+root+'/'+rel
    req=urllib.request.Request(url,headers={'User-Agent':'LeftToSolve-Math-Fleet'})
    with urllib.request.urlopen(req,timeout=90) as response:
        raw=response.read()
    assert blob(raw)==expected,rel
    dest=repo/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
with ThreadPoolExecutor(4) as pool:
    list(pool.map(materialize,files.items()))
command(['git','add','--sparse','--',*files],repo)
assert command(['git','write-tree'],repo)==tree
assert set(command(['git','diff','--cached','--name-status','--no-renames','HEAD'],repo).splitlines())=={'A\t'+p for p in files}
assert json.loads((repo/'data/catalog.json').read_text())['meta']['upstreamCommit']==formal
meta={'base':base,'tree':tree,'worker':source,'formal_conjectures':formal,'mathlib':mathlib,'checker_blob':blob((repo/'tools/check.sh').read_bytes()),'lint_blob':blob((repo/'tools/lint.py').read_bytes()),'files':files,'checkout':str(repo)}
(results/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n')
for path in files:
    out=results/Path(path).stem
    out.mkdir()
    lint=command(['python3','-I','tools/lint.py',path,'data/catalog.json'],repo)
    assert json.loads(lint)['ok']
    (out/'lint.json').write_text(lint+'\n')
    if args.prepare_only:
        continue
    verdict=out/'verdict.json'
    cmd=['bash','tools/check.sh',path,str(verdict)]
    (out/'command.json').write_text(json.dumps(cmd)+'\n')
    with (out/'checker.log').open('w') as log:
        q=subprocess.run(cmd,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT)
    (out/'exit.txt').write_text(str(q.returncode)+'\n')
    print(path,q.returncode,flush=True)
    q.check_returncode()
    v=json.loads(verdict.read_text())
    assert v.get('verdict')=='accepted' and v.get('file')==path and not v.get('errors')
    assert not re.search(r'[.]lean:\d+:\d+: warning:',v.get('log',''))
print('Prepared exact four-file tree' if args.prepare_only else 'Stock checker accepted all four files',tree)
