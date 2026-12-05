"""Estimate regulators to choose two fields. The certificate recomputes exact units."""
from itertools import combinations
from math import prod
from pathlib import Path
import json,subprocess,sys
from sympy import factorint
from special_fiber_rank import gp
root=Path(__file__).resolve().parent

def estimates(idx):
    r=json.loads((root/f'wide-paired-{idx}.json').read_bytes());abc=r['abc'];wanted={}
    for j,z in enumerate(r['classes']):
        if len(z['legs'])>=2 or any(op[1]==1 for op in z['legs']):continue
        wanted[j]=[prod(int(p) for p,e in factorint(abc[l]*abc[m]*z['squarefree'][3-l-m]).items() if e%2) for l,m in combinations(range(3),2)]
    fields=sorted(set(D for ds in wanted.values() for D in ds))
    if not fields:return []
    inp=f'print(vector({len(fields)},i,ceil(quadregulator(4*{fields}[i])/log(2))));\n'
    proc=subprocess.run([str(gp),'-fq','-s','96000000'],input=inp,text=True,capture_output=True,check=True,timeout=240)
    assert not proc.stderr and proc.stdout
    values=dict(zip(fields,json.loads(proc.stdout),strict=True))
    result=[[idx,j,sorted([[values[D],D] for D in ds])] for j,ds in wanted.items()]
    (root/f'wide-estimate-{idx}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(idx,[(j,a[1][0]) for _,j,a in result],flush=True);return result
if __name__=='__main__':
    for i in map(int,sys.argv[1:]):estimates(i)
