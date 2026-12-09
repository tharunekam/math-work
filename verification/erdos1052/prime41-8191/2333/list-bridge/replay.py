"""Rebuild both proof modules and replay their full objects with the pinned Lean kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--dependencies', type=Path, action='append', required=True,
                    help='Directory containing compiled forest or terminal dependencies')
parser.add_argument('--lean-bin', type=Path, required=True)
parser.add_argument('--init-artifacts', type=Path, required=True,
                    help='Pinned standard-library directory containing Init.olean and Init/')
args = parser.parse_args()
base = Path(__file__).resolve().parent
binary = args.lean_bin.resolve()
init = args.init_artifacts.resolve()
deps = [directory.resolve() for directory in args.dependencies]
os.chdir(base)
roots = [base,*deps,init]
env = {**os.environ,'PATH':str(binary)+':'+os.environ['PATH'],
       'LEAN_PATH':os.pathsep.join(map(str,roots)),'LEAN_NUM_THREADS':'1',
       'MALLOC_ARENA_MAX':'1','MIMALLOC_EAGER_COMMIT':'0','MIMALLOC_PURGE_DELAY':'0'}
modules = ['Force8191ListBalance','Force8191PortableFinal']
flags = ['-j1','-M850','-DElab.async=false','-DwarningAsError=true']
sha = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
rec = {'lean':subprocess.check_output(['lean','--version'],env=env,text=True).strip(),
       'source_sha256':{m+'.lean':sha(Path(m+'.lean')) for m in [*modules,'PublicAudit']},
       'dependency_sha256':{},'checks':[]}
for directory in deps:
    for file in sorted(directory.glob('*.lean')):
        if file.stem.startswith(('Seeds','Force8191')) and file.with_suffix('.olean').exists():
            rec['dependency_sha256'][file.stem] = {'source':sha(file), 'object':sha(file.with_suffix('.olean'))}

def check(command,environment,limit_mib):
    started=time.monotonic()
    with tempfile.TemporaryFile() as out:
        proc=subprocess.Popen(command,env=environment,stdout=out,stderr=subprocess.STDOUT)
        while True:
            pid,status,usage=os.wait4(proc.pid,os.WNOHANG)
            if pid:
                break
            try:
                lines=Path('/proc',str(proc.pid),'status').read_text().splitlines()
                rss=next((int(v.split()[1]) for v in lines if v.startswith('VmRSS:')),0)
                if rss>limit_mib*1024:
                    proc.kill()
            except FileNotFoundError:
                pass
            time.sleep(.05)
        proc.returncode=os.waitstatus_to_exitcode(status)
        out.seek(0)
        output=out.read().decode()
    item={'command':command,'exit':proc.returncode,'elapsed_seconds':round(time.monotonic()-started,2),
          'peak_rss_kib':usage.ru_maxrss,'output':output}
    rec['checks'].append(item)
    print(command[0],command[-1],item['exit'],output,flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)

for module in modules:
    check(['lean',*flags,'-o',module+'.olean',module+'.lean'],env,360)

for module in modules:
    # leanchecker enumerates all objects in its search path. Limit this view to
    # the project modules and Init while preserving every target and import part.
    with tempfile.TemporaryDirectory() as temporary:
        root=Path(temporary)
        library=root/'lib'/'lean'
        library.mkdir(parents=True)
        for directory in roots:
            for file in directory.rglob('*.olean'):
                if directory==init and not (file.name=='Init.olean' or 'Init' in file.relative_to(init).parts):
                    continue
                obj=library/file.relative_to(directory)
                if obj.exists():
                    continue
                obj.parent.mkdir(parents=True,exist_ok=True)
                if file.stem==module:
                    shutil.copyfile(file,obj)
                else:
                    obj.symlink_to(file)
                for ext in ['.server','.private']:
                    part=Path(str(file)+ext)
                    if part.is_file():
                        Path(str(obj)+ext).symlink_to(part)
        check(['leanchecker','-v',module],{**env,'LEAN_PATH':str(library),'LEAN_SYSROOT':str(root)},735)
check(['lean',*flags,'PublicAudit.lean'],env,360)
rec['object_sha256']={name:sha(Path(name+'.olean')) for name in modules}
rec['scope']='8191 divides n under the ordinary-prime list hypotheses. Extraction from the registered unitary-perfect assumptions is a separate Lean bridge.'
Path('receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
