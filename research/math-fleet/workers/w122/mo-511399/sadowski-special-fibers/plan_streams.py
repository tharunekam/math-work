from pathlib import Path
from itertools import combinations
from math import gcd,prod
import json,sys
from sympy import factorint
root=Path(__file__).resolve().parent
def plan(t):
    st=next(s for s in json.loads((root/'integral-classes.json').read_bytes()) if s['t']==t);abc=[1,12*t+7,12*t*t+19*t+8]
    sf=[int(prod(p for p,e in factorint(a).items() if e%2)) for a in abc];short=root/f'short-units-{t}-15000.json'
    opts=json.loads(short.read_bytes()) if short.exists() else [{} for r in st['classes']]
    out=[]
    for j,row in enumerate(st['classes']):
        d=row['squarefree'];hints={r[1]:r[0]+1 for r in opts[j].get('options',[])};ls=[]
        for i,l in combinations(range(3),2):
            s=sf[i]*sf[l]//gcd(sf[i],sf[l])**2;D=s*d[3-i-l]//gcd(s,d[3-i-l])**2
            est=hints.get(D);f=root/f'regulator-D-{D}.json'
            if f.exists() and f.stat().st_size:
                try:est=json.loads(f.read_bytes())[1]
                except ValueError:pass
            ls.append((D,est,i,l))
        out.append(sorted(ls,key=lambda u:(u[1] is None,u[1] or u[0])))
    return out
if __name__=='__main__':
    for t in map(int,sys.argv[1:]):
        for i,opts in enumerate(plan(t)):print(t,i,opts[0],flush=True)
