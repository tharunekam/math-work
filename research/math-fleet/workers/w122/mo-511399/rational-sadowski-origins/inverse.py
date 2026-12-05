"""Solve the rational-parameter inverse problem for each archived marked curve."""
from fractions import Fraction as Q
from math import isqrt,prod
from itertools import permutations
from functools import cache
from pathlib import Path
from sympy import Poly,symbols,QQ
import json
p=Path(__file__).resolve().parent
T=symbols('T')
@cache
def solv(q):
    # (c-b)/(bc-b) after substituting b=12t+7,c=12t²+19t+8.
    poly=Poly(q.denominator*(3*T+1)*(4*T+1)-q.numerator*(12*T+7)**2*(T+1),T,domain=QQ)
    return [Q(k) for k in poly.ground_roots()]
def square(x):
    if x<0:return None
    v=Q(isqrt(x.numerator),isqrt(x.denominator))
    return v if v*v==x else None
def all_t(E):
    ratios={(b-a)/(c-a) for a,b,c in permutations(E)}
    ts={t for q in ratios for t in solv(q)}
    return sorted((t,s) for t in ts if (s:=square(33*t*t+46*t+17)) is not None)
def run():
    local=p.parents[2]/'verification/mo-511399/all-triple-models.json'
    if local.is_file():records=json.loads(local.read_text())
    else:
        import gzip
        records=json.loads(gzip.decompress((p.parent/'reverse-normalization/all-triple-models.json.gz').read_bytes()))
    ans=[]
    for row in records:
        E=sorted(map(Q,row['roots']))
        for t,s in all_t(E):
            b=12*t+7;c=12*t*t+19*t+8;A=b*c;F=sorted((-b,-c,-A))
            if not A or len(set(F))!=3:continue
            scale=(E[2]-E[0])/(F[2]-F[0]);shift=E[0]-scale*F[0]
            same_order=all(v==scale*w+shift for v,w in zip(E,F))
            iso=square(scale) if same_order else None
            extra=[]
            if iso is not None:
                for x in (0,4*t+1,(21*t+13+3*s)/2):
                    y=square((1+x)*(1+b*x)*(1+c*x))
                    assert y is not None
                    U=scale*A*x+shift;V=iso**3*A*y
                    assert V**2==prod(U-e for e in E)
                    extra.append([str(U),str(V)])
            ans.append(dict(id=row['id'],t=str(t),s=str(s),isomorphic=iso is not None,scale=str(scale),shift=str(shift),extra=extra))
    print('models',len(records),'cubic ratios',solv.cache_info().currsize,'matches',len(ans),'isomorphic',sum(r['isomorphic'] for r in ans),flush=True)
    for r in ans:
        if r['isomorphic']:print(r['id'],r['t'],flush=True)
    (p/'inverse.json').write_text(json.dumps(ans,indent=2)+'\n')
if __name__=='__main__':run()
