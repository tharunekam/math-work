"""Run independent case certifications in bounded parallelism."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import subprocess
import sys
here=Path(__file__).resolve().parent
root=here.parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--seed',type=int,default=0)
parser.add_argument('--permutation',type=int)
parser.add_argument('--jobs',type=int,default=2)
parser.add_argument('cases',type=int,nargs='+')
opt=parser.parse_args()
family=here/('base' if opt.permutation is None else f'perm{opt.permutation}')/f'seed{opt.seed}'
family.mkdir(parents=True,exist_ok=True)
reference=next((root/'w125/w93/research/math-fleet/workers/w93/proofs').glob('*.lean'))
def run(i):
    extra=[] if opt.permutation is None else ['--permutation',str(opt.permutation)]
    cmd=[sys.executable,here/'cases.py','certify',str(i),'--seed',str(opt.seed),*extra,'--output',family,
         '--solver',root/'w125/cadical/build/cadical','--checker',root/'w125/drat-trim/lrat-check','--reference',reference]
    with (family/f'case{i}.log').open('w') as log:
        proc=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
    print(i,proc.returncode,flush=True)
    if proc.returncode:raise RuntimeError('Failed case '+str(i))
with ThreadPoolExecutor(opt.jobs) as pool:list(pool.map(run,opt.cases))
