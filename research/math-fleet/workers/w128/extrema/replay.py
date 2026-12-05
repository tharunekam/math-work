"""Kernel-check both complete classifications and audit the joined theorems."""
import argparse
import concurrent.futures
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--lean',type=Path,required=True)
parser.add_argument('--workers',type=int,default=2)
parser.add_argument('--width',type=int,nargs='+',choices=[26,32],default=[26,32])
parser.add_argument('--base',action='store_true')
args=parser.parse_args()
lean=args.lean.resolve()
version=subprocess.check_output([lean,'--version'],text=True)
assert 'version 4.33.1,' in version and '819816b2' in version
work=root.parent
widths=args.width
dirs=[root/f'check{n}' for n in widths]
env=dict(os.environ)
env['LEAN_PATH']=os.pathsep.join(str(x) for x in [*dirs,root,work/'smallbank/build',work/'adaptive',work/'cert',work/'window/check',work]) + os.pathsep + env.get('LEAN_PATH','')
def compile_file(path):
    output=path.with_suffix('.olean')
    start=time.monotonic()
    with path.with_suffix('.log').open('w') as log:
        p=subprocess.run([str(lean),'-j1','-M','2000','-o',str(output),path.name],cwd=path.parent,env=env,stdout=log,stderr=subprocess.STDOUT)
    if p.returncode or not output.is_file() or output.stat().st_size<256:
        raise RuntimeError(f'{path.name} returned {p.returncode}; see {path.with_suffix(".log")}')
    print(path.name,'passed',round(time.monotonic()-start,2),flush=True)
if args.base:
    for name in ['Extrema','ExtremaData','ExtremaSplit']:
        compile_file(root/(name+'.lean'))
    for n in widths:
        subprocess.run(['python3',str(root/'generate.py'),str(n)],check=True)
parts={n:sorted((root/f'check{n}').glob('CheckExtrema*Part*.lean')) for n in widths}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as executor:
    tasks=[]
    for i in range(max(map(len,parts.values()))):
        for n in widths:
            if i<len(parts[n]):
                tasks.append(executor.submit(compile_file,parts[n][i]))
    for task in tasks:
        task.result()
for n in widths:
    directory=root/f'check{n}'
    source=directory/f'Classify{n}.lean'
    compile_file(source)
    axioms=re.search(r'depends on axioms:\s*\[([^\]]*)\]',source.with_suffix('.log').read_text()).group(1)
    assert set(axioms.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    files=[root/(v+'.lean') for v in ['Extrema','ExtremaData','ExtremaSplit']]+[root/'generate.py',source,*parts[n]]
    receipt={'width':n,'count':{26:80,32:121}[n],'axioms':axioms.split(', '),'version':version.strip(),
             'sha256':{str(f.relative_to(root)):sha256(f.read_bytes()).hexdigest() for f in files}}
    (directory/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
