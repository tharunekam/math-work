"""Reconstruct the nine ternary forms and replay their reduced-chart discovery."""
from ast import literal_eval
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os,sys
here=Path(__file__).resolve().parent
runtime=here.parent/'elliptic/runtime/usr'
env=dict(os.environ,LD_LIBRARY_PATH=str(runtime/'lib/x86_64-linux-gnu'))
r=run([str(runtime/'bin/gp'),'-fq','-s','192M','nine_cover.gp'],text=True,capture_output=True,check=True,cwd=here,env=env)
assert not r.stderr
rows=[]
for line in r.stdout.splitlines():
 if line.startswith('unit '):m,n=literal_eval(line[5:line.index(' max')])
 if line.startswith('reduced '):rows.append(' '.join(map(str,[0,m,n,*literal_eval(line[line.index('['):])])))
assert len(rows)==9
def python(name,data):
 return run([sys.executable,str(here/name)],input=data,text=True,capture_output=True,check=True)
a=python('local_ternary.py','\n'.join(rows)+'\n')
b=python('nine_split.py',a.stdout)
assert b.stderr==(here/'nine_split_lifts.txt').read_text()
with TemporaryDirectory() as temp:
 exe=Path(temp)/'scan'
 run(['g++','-O3','-std=c++17',str(here/'ternary_search.cpp'),'-o',str(exe)],check=True)
 s=run([str(exe),'700'],input=b.stdout,text=True,capture_output=True,check=True)
 assert sorted(l for l in s.stdout.splitlines() if l.startswith('POINT'))==sorted(l for l in (here/'nine_split700.txt').read_text().splitlines() if l.startswith('POINT'))
 print('reproduced nine unit classes,',len(a.stdout.splitlines()),'locally surviving forms,',len(b.stdout.splitlines()),'split charts,',s.stdout.count('POINT '),'exact points')
