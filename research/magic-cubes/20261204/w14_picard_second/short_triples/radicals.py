"""Certify the last cube for all triples of the seven low-degree, t=27-positive rows."""
from pathlib import Path
from functools import lru_cache
from math import gcd
import ast
import re
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'global_after6'))
import all_axis_branch as audit
from all_axis_branch import W,div
polys={};config=[]
for row in (here/'bounds.log').read_text().splitlines():
    if row.startswith('triple '):
        config.append(tuple(map(int,row.split()[1:])))
    if m:=re.fullmatch(r'pol (\d+) (\d+) (\[.*?\]) (\[.*?\])',row):
        i,j=map(int,m.groups()[:2]);polys[i,j]=tuple(ast.literal_eval(v) for v in m.groups()[2:])
def ev(a,t,M):
    y=0
    for x in a:y=(y*t+x)%M
    return y
@lru_cache(maxsize=100000)
def values(i,t,M):
    try:
        return tuple(div(ev(nums,t,M),ev(den,t,M),M) for nums,den in (polys[i,k] for k in (1,2)))
    except ValueError:return None
def data(t,M,_f,idx):
    if gcd((t*t-81)*(t*t+15),M)!=1:raise ValueError
    i,j,k=config[idx][:3]
    a,b,c=(values(p,t,M) for p in (i,j,k))
    if a is None or b is None or c is None:raise ValueError
    D=(a[0]**3-b[0]**3)%M
    if gcd(D,M)!=1:raise ValueError
    return D,(c[0]**3-b[0]**3)%M,W(a[0],b[0],D,M),W(a[1],b[1],D,M)
if __name__=='__main__':
    assert len(config)==35 and len(polys)==14
    audit.here=here;audit.CAPS=[[v[-1] for v in config]];audit.pair=data
    for idx in map(int,sys.argv[1:]):audit.run(0,idx)
