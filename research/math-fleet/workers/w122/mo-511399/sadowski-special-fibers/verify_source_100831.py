"""Replay the complete fiber from its integer and modular certificates."""
from pathlib import Path
import json,subprocess,sys
from math import prod,isqrt
from verify_orbit_sieve import replay
from indexed_norm import indexed_records
from replay_source_gaps import verify as verify_gap
from elementary_classes import run
from fast_project import fast_records
from pell_fibers import records
from sympy import factorint
from global_source_100831 import certificate
root=Path(__file__).resolve().parent
read=lambda p:json.loads((root/p).read_bytes())
t=100831;run(t)
for j in (3,4,5,6,7,8,9,11,13):
    r=read(f'indexed-class-{t}-{j}.json')['result']
    assert replay(r,solver=indexed_records)
for j in (0,2,12):
    r=read(f'paired-source-{t}-{j}.json');verify_gap(t,j)
    leg=r['legs'][0];D=leg['D'];a,b=[r['abc'][i] for i in leg['pair']];k=b-a;h=2*a*b;g=a+b
    fs=factorint(k);end=h*10**r['finite_exponent']+g
    result=[]
    for solver in (records,fast_records):
        n=0;points=set()
        for u,v in solver(D,k,fs,end):
            n+=1;x,rem=divmod(u-g,h)
            if rem or x<=0:continue
            w=[1+A*x for A in r['abc']]
            if all(z%d==0 and isqrt(z//d)**2==z//d for z,d in zip(w,r['squarefree'])):
                y=isqrt(prod(w));assert y*y==prod(w);points.add((x,y))
        result.append([[list(s) for s in sorted(points)],n])
    assert result[0]==result[1]==[r['marks'],r['norms']]
for args in (['close_exponent_class.py'],['source_mark_exponent.py','10','1927583']):
    subprocess.run([sys.executable,*args],cwd=root,check=True)
assert certificate()==read('complete-source-100831.json')
print('REPLAYED all fourteen squareclasses, five positive inputs',flush=True)
