"""Exact integral separators for bounded counts of abstract missing-pivot hyperplane cuts."""
from fractions import Fraction
from itertools import combinations
from math import comb,gcd
from pathlib import Path
import argparse,importlib.util,json
base=Path(__file__).parent
s=importlib.util.spec_from_file_location('scan',base/'scan.py');scan=importlib.util.module_from_spec(s);s.loader.exec_module(scan)

def bound(case,mods,roster):
    add,blocks,tri=scan.inputs(case,mods);caps=[0]*19
    for v in roster:
        n=v.bit_count()
        if n<10:caps[n]=729;continue
        held=[b for b in blocks if b&v==b]
        assert len(held)==n-8
        maximum=1 if any(not (b&c) for b,c in combinations(held,2)) else 3
        pts=[x for x in range(32) if v>>x&1]
        orbit={sum(1<<add[g][x] for x in pts) for g in range(32)}
        caps[n]=min(729,caps[n]+maximum*len(orbit))
    return caps,tri

def gap(c,caps,tri):
    target=[729,32*243,comb(32,2)*81,comb(32,3)*27]
    guaranteed=sum(a*b for a,b in zip(c,target))-27*tri*max(c[3],0)
    pointwise=sum(cap*max(0,sum(c[k]*comb(n,k) for k in range(4))) for n,cap in enumerate(caps))
    return guaranteed,pointwise

def solve(caps,tri):
    import numpy as np
    from scipy.optimize import linprog
    ns=[i for i in range(19) if caps[i]]
    target=[729,32*243,comb(32,2)*81,comb(32,3)*27]
    mat=[]
    for j,n in enumerate(ns):
        mat.append([comb(n,k) for k in range(4)]+[-int(i==j) for i in range(len(ns))]+[0])
    mat.append([0,0,0,1]+[0]*len(ns)+[-1])
    z=linprog([-v for v in target]+[caps[i] for i in ns]+[27*tri],A_ub=mat,b_ub=[0]*len(mat),
              bounds=[(-1,1)]*4+[(0,None)]*(len(ns)+1),method='highs-ds',options={'threads':1,'parallel':False})
    if not z.success or z.fun>=-1e-8:return None
    v=[Fraction(float(x)).limit_denominator(100000) for x in z.x[:4]]
    from math import lcm
    den=lcm(*(x.denominator for x in v));c=[int(den*x) for x in v];d=gcd(*c);c=[x//d for x in c]
    g,p=gap(c,caps,tri)
    if g<=p:raise RuntimeError('separation failed exact verification')
    return c

def main():
    p=argparse.ArgumentParser();p.add_argument('catalogues',type=Path);p.add_argument('masks',type=Path);p.add_argument('--solve',action='store_true');a=p.parse_args()
    dst=base/'size-certificates.json';result={} if a.solve else json.loads(dst.read_bytes())
    for group,mods in [('16x2',[16,2]),('8x4',[8,4]),('4x4x2',[4,4,2])]:
        j=json.loads((a.catalogues/f'classes-{group}.json').read_bytes())
        for case in j['classes']:
            key=f"{group}-{case['id']}";xs=list(map(int,(a.masks/(key+'.txt')).read_text().split()))
            caps,tri=bound(case,mods,xs)
            if a.solve:result[key]=solve(caps,tri)
            co=result[key]
            if co is None:continue
            g,p=gap(co,caps,tri);assert g>p
            print(key,co,'required ≥',g,'maximum',p)
    if a.solve:dst.write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
