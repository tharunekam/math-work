"""Rebuild the full prime partial-class proof and reimport its result into the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

base = Path(__file__).resolve().parent
workspace = base.parents[1]
parser=argparse.ArgumentParser()
parser.add_argument('--lean',type=Path,default=workspace/'checker-runtime/lean/bin/lean')
parser.add_argument('--deps',default=os.pathsep.join(map(str,[workspace/'new-run/pentagons',workspace/'next-factor'])))
parser.add_argument('--receipt',type=Path,default=base/'prime-partial-complete-kernel.json')
args=parser.parse_args()
lean=args.lean.resolve()
modules=['CyclicRuler','RegularOrders','RulerArithmetic','PrimeRuler','PrimeFiber','PrimeFiberOrders',
         'PrimeTruncate','PrimePartialLabels','PrimeInverseLabels','PartialSwitch','PrimePartialBase',
         'PrimePartialCoordinates','PrimePartialShell','PrimePartialInterval','PrimePartial']
sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
rows=[]
with tempfile.TemporaryDirectory(dir=base) as build:
    build=Path(build)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build),*(str(Path(p).resolve()) for p in args.deps.split(os.pathsep))]))
    for module in modules:
        src=base/(module+'.lean')
        obj=build/(module+'.olean')
        current=base/(module+'.olean')
        refhash=sha(current) if current.is_file() else None
        for attempt in range(8):
            for _ in range(30):
                if shutil.disk_usage(build).free>=4*1024*1024: break
                time.sleep(2)
            cp=subprocess.run([str(lean),'-j1','-o',str(obj),str(src)],env=env,capture_output=True,text=True)
            log=cp.stdout+cp.stderr
            print(module,cp.returncode,log,flush=True)
            if cp.returncode or any(x in log for x in ('error:','warning:','sorryAx')):
                raise SystemExit(1)
            if obj.is_file() and obj.stat().st_size>=1024:
                if not current.is_file() or obj.stat().st_size>=current.stat().st_size:
                    break
            print('Retrying incomplete object write',module,flush=True)
            obj.unlink(missing_ok=True)
            time.sleep(3)
        else:
            raise RuntimeError('unable to write complete object for '+module)
        if refhash is not None and sha(obj)==refhash:
            obj.unlink()
            os.link(current,obj)
        rows.append({'module':module,'sha256':sha(src),'olean_sha256':sha(obj),'returncode':cp.returncode,'axioms':log.strip().splitlines()})
    replay=build/'Audit.lean'
    replay.write_text('import PrimePartial\n#print axioms Ramsey552.PrimePartial.possible\n#check Ramsey552.PrimePartial.possible\n')
    cp=subprocess.run([str(lean),'-j1',str(replay)],env=env,capture_output=True,text=True)
    log=cp.stdout+cp.stderr
    print('final reimport',cp.returncode,log,flush=True)
    if cp.returncode or 'sorryAx' in log or 'depends on axioms:' not in log: raise SystemExit(1)
    args.receipt.write_text(json.dumps({
        'theorem':'Ramsey552.PrimePartial.possible','lean':subprocess.check_output([str(lean),'--version'],text=True).strip(),
        'modules':rows,'final_reimport':log.strip().splitlines()
    },indent=2)+'\n')
