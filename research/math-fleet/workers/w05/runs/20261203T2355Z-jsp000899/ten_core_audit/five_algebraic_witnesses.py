"""Direct rational quotient-field verification of five ten-point pattern witnesses."""
import json
from itertools import combinations,product
from pathlib import Path
from fractions import Fraction
import sympy as S

BASE=Path(__file__).resolve().parents[1]
r,h=S.symbols('r h')
PAIRS=list(combinations(range(10),2))

def euclidean_equality(M,values):
    lookup={}
    for (i,j),v in zip(PAIRS,values):
        color=M[i][j]
        assert v!=0 and lookup.setdefault(color,v)==v
    assert len(set(lookup.values()))==len(lookup)<=6
    return lookup

def interval_eval(p,a,b):
    lo=hi=0
    for c in S.Poly(p,r,domain=S.QQ).all_coeffs():
        z=[lo*a,lo*b,hi*a,hi*b]
        lo,hi=min(z)+c,max(z)+c
    return lo,hi

def pentagon(row):
    P=S.Poly(S.sympify(row['minimal_polynomial'],locals={'_x':r}),r,domain=S.QQ)
    assert P.is_irreducible
    phi=P.as_expr()
    rem=lambda f:S.rem(f,phi,r,domain=S.QQ)
    # cos(k*pi/5), for k=0..9, with h the formal positive square root of 5.
    cos=[1,(h+1)/4,(h-1)/4,(1-h)/4,-(h+1)/4,-1,-(h+1)/4,(1-h)/4,(h-1)/4,(h+1)/4]
    values=[]
    for i,j in PAIRS:
        angle_i=2*(i%5)+row['shift_pi_over_five']*(i//5)
        angle_j=2*(j%5)+row['shift_pi_over_five']*(j//5)
        ri=1 if i<5 else r
        rj=1 if j<5 else r
        a=S.expand(ri**2+rj**2-2*ri*rj*cos[(angle_i-angle_j)%10])
        values.append(a)
    M=row['matrix']
    groups={}
    for (i,j),v in zip(PAIRS,values): groups.setdefault(M[i][j],[]).append(v)
    equations=[S.expand(v-vs[0]) for vs in groups.values() for v in vs[1:]]
    # Recover the positive sqrt(5) from the prescribed squared-length equalities.
    sroot=None
    for v in equations:
        s=rem(v.coeff(h))
        if s!=0:
            sroot=rem(-rem(v.subs(h,0))*S.invert(s,phi,r,domain=S.QQ))
            break
    assert sroot is not None and rem(sroot*sroot-5)==0
    isolating=[]
    for (a,b),mult in P.intervals(eps=S.Rational(1,100000)):
        if 0<a<=b<1 and interval_eval(sroot,a,b)[0]>0:
            isolating.append([str(a),str(b)])
    assert isolating, (P,sroot)
    actual=euclidean_equality(M,[rem(v.subs(h,sroot)) for v in values])
    return {'radius_polynomial':str(phi),'valid_isolating_intervals':isolating,'sqrt5_as_polynomial':str(sroot),'phase_units_pi_over_5':row['shift_pi_over_five'],'reduced_squared_palette':{int(k):str(v) for k,v in actual.items()},'checked_pairs':len(PAIRS)}

def harborth(row):
    q=S.Symbol('q')
    red=lambda f:S.rem(f,q*q-3,q,domain=S.QQ)
    t=(q-1)/2
    coords=[(1,0),(-1,0),(0,1),(0,-1)]+[(u*t,v*t) for u,v in product([-1,1],repeat=2)]+[(2-q,0),(0,2-q)]
    ds=[red((coords[i][0]-coords[j][0])**2+(coords[i][1]-coords[j][1])**2) for i,j in PAIRS]
    actual=euclidean_equality(row['matrix'],ds)
    return {'coordinate_field':'q^2=3, q>0','checked_pairs':len(PAIRS),'reduced_squared_palette':{int(k):str(v) for k,v in actual.items()}}

if __name__=='__main__':
    rows=json.loads((BASE/'ten_point_cores/reconstructed.json').read_text())
    out={i:pentagon(rows[i]) for i in range(221,225)}
    out[225]=harborth(rows[225])
    print(json.dumps(out,sort_keys=True,indent=2))
