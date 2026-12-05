"""A (3,3) curve through eight source nodes and seven marked points constructs an eighth."""
import json,sys,random
from itertools import combinations,product
from pathlib import Path
from math import prod
import sympy as sp
from fractions import Fraction as Q
from generate import NODES,p,u,v,ec,triple,value,root,mul,sym
mon=list(product(range(4),repeat=2))
def ev(x,y):
    return [(int(i==3) if x is None else x**i)*(int(j==3) if y is None else y**j) for i,j in mon]
base=[]
for i,(x,y) in enumerate(NODES):
    if i==7:continue
    r=ev(x,y)
    if i==6:base.extend([[sp.re(z) for z in r],[sp.im(z) for z in r]])
    else:base.append(r)
def main(N,B):
    src=json.loads(Path('parameter-depth2.json').read_bytes())
    points={tuple(map(sp.Rational,v['uv'])) for v in src['special']};before=len(points)
    tuples=list(combinations(sorted(points),7));random.Random(511399).shuffle(tuples)
    stats={'tested':0,'linearDimension':0,'zeroResultant':0,'before':before}
    for ss in tuples[:N]:
        stats['tested']+=1;A=sp.Matrix(base+[ev(x,y) for x,y in ss]);ker=A.nullspace()
        if len(ker)!=1:continue
        stats['linearDimension']+=1
        V=sp.Poly(sum(c*u**i*v**j for c,(i,j) in zip(ker[0],mon)),v,u,domain=sp.QQ).clear_denoms(convert=True)[1].as_expr()
        R=sp.Poly(sp.resultant(p,V,v),u,domain=sp.QQ)
        if not R:stats['zeroResultant']+=1;continue
        # Remove compulsory projections instead of factoring the full polynomial.
        for h in [0,1,-1,*(a for a,b in ss)]:
            f=sp.Poly(u-h,u,domain=sp.QQ)
            while R.degree()>0 and R.eval(h)==0:R=R.exquo(f)
        while R.degree()>1 and R.rem(sp.Poly(u*u+1,u,domain=sp.QQ)).is_zero:R=R.exquo(sp.Poly(u*u+1,u,domain=sp.QQ))
        for h in R.ground_roots():
            if h in (0,1,-1):continue
            P=sp.gcd(sp.Poly(p.subs(u,h),v),sp.Poly(V.subs(u,h),v))
            for k in P.ground_roots():
                if k in (0,1,-1) or max(int(abs(z)).bit_length() for q in [h,k] for z in q.as_numer_denom())>B:continue
                assert not p.subs({u:h,v:k})
                points.update(sym(h,k))
    rows=[]
    for x,y in sorted(points):
        a,b,c=triple(Q(x),Q(y))
        if not all([a,b,c]) or len({a,b,c})!=3:continue
        assert all(root(1+i*j) is not None for i,j in [(a,a),(a,b),(b,b),(a,c),(b,c)])
        rs=ec((a,b,c));assert mul(rs,(Q(1),root(value(rs,Q(1)))),3) is None
        rows.append(dict(uv=[str(x),str(y)],abc=list(map(str,[a,b,c]))))
    return dict(stats=stats,upperBitHeight=B,curvePoints=len(points),special=rows)
if __name__=='__main__':print(json.dumps(main(int(sys.argv[1]),int(sys.argv[2])),separators=(',',':')))
