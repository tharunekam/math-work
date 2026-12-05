"""Exhaust the phase choices modulo affine shears, holding one order of each Sidon representation."""
from collections import Counter
from itertools import product
from pathlib import Path
import ctypes,json,runpy
root=Path(__file__).parent
rigid=runpy.run_path(str(root/'screen-rigid-bose.py'))
b=rigid['b'];label=rigid['old']['label']
qq=json.loads((root/'sidon-nine.json').read_text())
lib=ctypes.CDLL('/tmp/check-partial-hulls.so');lib.check_partial.argtypes=[ctypes.POINTER(ctypes.c_short),ctypes.POINTER(ctypes.c_int)]
def basis_rows(rows):
    pivots={};which=[]
    for j,r in enumerate(rows):
        v=[1,*r]
        for p,w in sorted(pivots.items()):
            n=v[p];v=[(a-n*b)%3 for a,b in zip(v,w)]
        if any(v):
            p=next(i for i,a in enumerate(v) if a)
            c=v[p];pivots[p]=[(a*c)%3 for a in v]
            which.append(j)
    return which
def test(spec,K,phase):
    D=(ctypes.c_short*2187)(*([-1]*2187));D[1]=D[2]=0
    for i,j,k in spec:
        P=(K[i]+(phase[i],),K[j]+(phase[j],),K[k]+((phase[k]+1)%3,))
        v=label(tuple(sum(w)%3 for w in zip(*P)))
        for a in P:
            for b1 in P:
                if a!=b1:
                    d=label(tuple((x-y)%3 for x,y in zip(a,b1)));assert D[d]==-1;D[d]=v
    ret=lib.check_partial(D,(ctypes.c_int*3)())
    return int(ret)
results=[];done=set();total=Counter()
for fact,inf,spec in rigid['specifications']():
    if fact in done:continue
    done.add(fact)
    for group in qq:
        dim=group['affine_dimension']
        for type_i,r in enumerate(group['representatives']):
            K=[t+(0,)*(6-dim) for t in b['sidon_points'](group,r)]
            piv=basis_rows(K);assert len(piv)==dim+1
            free=sorted(set(range(9))-set(piv));cases=Counter()
            for phase_free in product(range(3),repeat=len(free)):
                ph=[0]*9
                for j,v in zip(free,phase_free):ph[j]=v
                code=test(spec,K,ph);cases[code]+=1;total[code]+=1
            results.append([fact,inf,dim,type_i,dict(cases)])
assert len(results)==450 and sum(total.values())==7290
print(json.dumps({'fixed_row_order':True,'phase_equivalence':'addition of affine F3-valued functions on the row span','totals_by_status':dict(total),'results':results},separators=(',',':')))
