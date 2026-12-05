"""Compile independent certificate modules with a bounded number of local workers."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import subprocess
import shutil
import sys
import time

parser=argparse.ArgumentParser();parser.add_argument('module');parser.add_argument('--workers',type=int,default=2);parser.add_argument('--lean',type=Path)
args=parser.parse_args();here=Path(__file__).resolve().parent
source=here/args.module
root=here.parents[1]
scratch_lean=root/'checker-env/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'
lean=args.lean or shutil.which('lean') or scratch_lean
version=subprocess.check_output([lean,'--version'],text=True)
if 'version 4.33.1,' not in version:
    raise RuntimeError('The certificate run requires Lean 4.33.1')
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(filter(None,[*(str(p) for p in [source,here,here.parent/'cert',here.parent/'window/check',here.parent]),env.get('LEAN_PATH','')]))
def compile_one(file):
    key=file.stem
    output=source/(key+'.olean')
    log=source/(key+'.log')
    start=time.monotonic()
    with log.open('w') as f:
        result=subprocess.run([lean,'-j1','-o',output,file],env=env,stdout=f,stderr=subprocess.STDOUT)
        f.write(f'\nexit={result.returncode}\n')
    print(key, 'exit',result.returncode,'seconds',round(time.monotonic()-start,2),flush=True)
    return result.returncode==0

parts=sorted(source.glob(args.module+'Part*.lean'))
with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as workers:
    completed=list(workers.map(compile_one,parts))
if not all(completed):sys.exit(1)
sys.exit(0 if compile_one(source/(args.module+'.lean')) else 1)
