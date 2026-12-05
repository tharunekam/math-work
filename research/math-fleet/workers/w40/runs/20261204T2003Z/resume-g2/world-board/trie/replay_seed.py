"""Replay each normalized 17,329-world seed proof in Lean's kernel with an exact target Common.olean."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time


def digest(path):
    with path.open('rb') as f:return sha256(f.read()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('original',type=Path);p.add_argument('target_common',type=Path);p.add_argument('stage',type=Path)
    p.add_argument('--lean',type=Path,required=True);p.add_argument('--count',type=int,default=15)
    p.add_argument('--await-original',action='store_true',help='Original seed jobs are running concurrently')
    args=p.parse_args();src=args.original.resolve();stage=args.stage.resolve();stage.mkdir(exist_ok=True,parents=True)
    common=args.target_common.resolve();lean=args.lean.resolve();checker=lean.parent/'leanchecker'
    env=dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(stage))
    edition=subprocess.check_output([lean,'--version'],cwd=stage,env=env,text=True).strip()
    def same_file(source,target):
        if target.exists():
            if digest(source)!=digest(target):raise ValueError('Existing file differs: '+str(target))
        else:
            try:os.link(source,target)
            except OSError:shutil.copyfile(source,target)
    same_file(common,stage/'Common.olean')
    helper=Path(__file__).with_name('SeedChunks.lean')
    same_file(helper,stage/'SeedChunks.lean')
    common_hash=digest(common)
    def check(module,cmd,mode):
        t=time.monotonic();run=subprocess.run(list(map(str,cmd)),cwd=stage,env=env,capture_output=True,text=True)
        receipt={'module':module,'mode':mode,'command':list(map(str,cmd)),'elapsed_seconds':round(time.monotonic()-t,3),
                 'exit_code':run.returncode,'stdout':run.stdout,'stderr':run.stderr,'target_common_sha256':common_hash,
                 'source_sha256':digest(stage/(module+'.lean')),'lean_version':edition}
        if run.returncode==0:receipt['olean_sha256']=digest(stage/(module+'.olean'))
        (stage/(module+'.replay.json')).write_text(json.dumps(receipt,indent=2)+'\n')
        if run.returncode or run.stderr or 'warning:' in run.stdout or 'sorryAx' in run.stdout:raise RuntimeError(str(receipt))
        print(module,mode,receipt['elapsed_seconds'],flush=True)
    def compile(module):
        check(module,[lean,'-j1','-DElab.async=false','-s','131072','-o',module+'.olean',module+'.lean'],'source compilation')
    compile('SeedChunks')
    for i in range(args.count):
        for part in ['GlobalSeed','GlobalPrefix']:
            name=part+str(i);evidence=src/(name+'.json')
            while not evidence.exists() and args.await_original:time.sleep(1)
            row=json.loads(evidence.read_bytes())
            if row['exit_code'] or row['source_sha256']!=digest(src/(name+'.lean')) or row['olean_sha256']!=digest(src/(name+'.olean')):
                raise ValueError('Original source receipt differs: '+name)
            same_file(src/(name+'.lean'),stage/(name+'.lean'))
            if part=='GlobalSeed':
                same_file(src/(name+'.olean'),stage/(name+'.olean'))
                check(name,[checker,'-v',name],'kernel replay against the exact target Common')
            else:compile(name)


if __name__=='__main__':main()
