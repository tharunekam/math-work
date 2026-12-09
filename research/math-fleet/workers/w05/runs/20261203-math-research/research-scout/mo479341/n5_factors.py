from n5_blocks import build
from functools import cache
import sympy as sp
from functools import reduce
from sympy.polys.rings import ring
from pathlib import Path
import json,sys,time
R,x,y,z,w=ring('x,y,z,w',sp.QQ)
var={1:R.one,2:x,3:y,4:z,5:w}
T={k:sp.prod(var[i] for i in k) for k in [(1,)*5,(1,1,1,2),(1,1,3),(1,2,2),(1,4),(2,3),(5,)]}
D=Path(__file__).parent
def calc(k,B):
    n=next(iter(B.values())).rows
    A=[[sum((T[t]*R.domain.convert(B[t][i,j]) for t in T),R.zero) for j in range(n)] for i in range(n)]
    @cache
    def det(mask):
        if not mask:return R.one
        i=mask.bit_count()-1;res=R.zero
        for j in range(n):
            if mask>>j&1 and A[i][j]:
                term=A[i][j]*det(mask^(1<<j))
                res+=-term if (mask>>(j+1)).bit_count()%2 else term
        return res
    poly=det((1<<n)-1);det.cache_clear()
    name=''.join('p' if i==1 else 'm' for i in k[:2])+('triv' if k[2] else 'non')
    def ser(f):
        return [[list(a),str(v)] for a,v in sorted(f.items())]
    (D/f'{name}-det.json').write_text(json.dumps(ser(poly),separators=(',',':')))
    print(name,n,'det monomials',len(poly),'integer denom',max(v.denominator for v in poly.values()),flush=True)
    start=time.monotonic()
    unit,fac=poly.factor_list()
    print(name,'factored',time.monotonic()-start,[(f.degree(w),len(f),a) for f,a in fac],flush=True)
    (D/f'{name}-factors.json').write_text(json.dumps({'n':n,'unit':str(unit),'factors':[[a,ser(f)] for f,a in fac]},separators=(',',':')))
for k,b in sorted(build().items(),key=lambda q:next(iter(q[1].values())).rows):
    if k in [(1,-1,False),(-1,-1,False)]:continue
    if len(sys.argv)>1 and next(iter(b.values())).rows!=int(sys.argv[1]):continue
    calc(k,b)
