#!/usr/bin/env python3
"""Reconstruct all sources, exact square checks, the three-way union and point pools."""
import json, os, shutil, subprocess, tempfile
from pathlib import Path

root=Path(__file__).resolve().parent
expected=json.loads((root/'exact-results.json').read_text())
with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
    home=Path(tmp)
    for name in ['pure-seeds.mjs','mixed-seeds.mjs','all-kernels.py','square-mask.cpp','check-marks.mjs','verify-union.py','self-group.mjs','last-divisors.py']:
        shutil.copyfile(root/name,home/name)
    env=dict(os.environ,TMPDIR=str(home.resolve()))
    def run(*words,inp=None,out=None):
        subprocess.run(words,check=True,cwd=home,env=env,stdin=inp,stdout=out)
    def verify(name):
        assert json.loads((home/name).read_text())==expected[name],name
        print('verified',name,flush=True)
    run('node','pure-seeds.mjs','10000');verify('self-pair.json')
    run('node','mixed-seeds.mjs','3500','mixed3500.txt');verify('mixed-seeds-3500.json')
    run('python3','all-kernels.py','--rows','2000','--digits','100')
    run('g++','-O3','-std=c++17','square-mask.cpp','-o','square-mask')
    for domain,verdict in [('pure','self-mixed.json'),('mixed3500','mixed3500-verdict.json'),('all-kernels','all-kernels-verdict.json')]:
        with (home/(domain+'.txt')).open('rb') as src,(home/(domain+'.candidates')).open('wb') as dst:
            run('./square-mask','65536',inp=src,out=dst)
        run('node','check-marks.mjs',domain);verify(verdict)
    run('python3','verify-union.py');verify('self-union.json')
    for row in range(21):run('node','self-group.mjs',str(row),'18')
    run('python3','last-divisors.py');verify('half-groups.json')
