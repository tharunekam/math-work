#!/usr/bin/env python3
"""Replay the c=a+b prime-power and 41-fiber tests using the earlier construction sources."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

def main():
    ps=argparse.ArgumentParser()
    ps.add_argument('sum_pencil', type=Path,help='directory containing the prior PositiveInputs.md and exact-results.json')
    old=ps.parse_args().sum_pencil.resolve()
    here=Path(__file__).resolve().parent
    expected=json.loads((here/'plane-power-results.json').read_text())
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as td:
        tmp=Path(td).resolve()
        env={**os.environ,'TMPDIR':str(tmp),'LC_ALL':'C'}
        def run(*args,**kw):
            return subprocess.run(args,cwd=tmp,env=env,check=True,**kw)
        run('node',old/'pure-seeds.mjs','10000')
        run('node',old/'mixed-seeds.mjs','3500','mixed3500.txt')
        run('python3',old/'all-kernels.py','--rows','2000','--digits','100')
        with (tmp/'pairs.txt').open('w') as out:
            for file in ('pure.txt','mixed3500.txt','all-kernels.txt'):
                with (tmp/file).open() as source:
                    for line in source:
                        a,b,*_=line.split();out.write(a+' '+b+'\n')
        run('sort','-T',str(tmp),'-S','12M','-u','pairs.txt','-o','unique.txt')
        run('g++','-O3','-std=c++17',here/'plane-powers.cpp','-lgmpxx','-lgmp','-o','plane-powers')
        with (tmp/'unique.txt').open() as source:
            out=run('./plane-powers','97',stdin=source,capture_output=True,text=True)
        assert not out.stdout.strip()
        assert out.stderr.strip()==expected['all_models']
        run('g++','-O3','-std=c++17',old/'square-mask.cpp','-o','all-kernels-mask')
        union=json.loads((old/'exact-results.json').read_text())['self-union.json']
        (tmp/'self-union.json').write_text(json.dumps(union))
        out=run('python3',here/'plane-rich.py',capture_output=True,text=True)
        assert json.loads(out.stdout)==expected['rich']
        print(json.dumps({'prime_power':out.returncode,'all_models':expected['all_models'],'rich_tests':expected['rich']['tests']}))
if __name__=='__main__':main()
