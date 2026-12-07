"""Check the least slack over the central third of each strictly sparse ray pair."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

source=Path(__file__).resolve().parent
expected=json.loads((source/'replay-counts.json').read_bytes())
minima={'7': (4,29123), '85': (7,133232), '87': (7,133232)}
def run(*args,**kwargs):
    return subprocess.run(args,check=True,**kwargs)

with TemporaryDirectory() as folder:
    work=Path(folder)
    run('node',source/'emit-original-rays.mjs',work)
    for program in ('verify-central-slack','check-segments'):
        run(os.environ.get('CXX','c++'),'-std=c++20','-O3','-UNDEBUG',source/(program+'.cpp'),'-o',work/program)
    for root,info in expected.items():
        rays=work/('rays-'+root+'.txt')
        assert hashlib.sha256(rays.read_bytes()).hexdigest()==info['rays_sha256']
        binary=work/(root+'.bin')
        run(work/'check-segments',rays,work/'open.txt','0',str(info['rays']),binary,stdout=subprocess.DEVNULL)
        assert hashlib.sha256(binary.read_bytes()).hexdigest()==info['witnesses_sha256']
        result=run(work/'verify-central-slack',rays,binary,capture_output=True,text=True)
        least,counts=map(json.loads,result.stdout.splitlines())
        assert tuple(least['minimum'])==minima[root]
        assert all(counts[k]==info[k] for k in counts)
        print(root,least,counts,flush=True)
