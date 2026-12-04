"""Independent exact audit of the explicit marked-Picard rank-two seed.

No discovery code is imported.  All identities are checked in Q(t), and
the displayed positive specialization is checked with Fraction arithmetic.
This audits an auxiliary six-root construction, not a complete cube grid.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import sympy as s

t, u = s.symbols('t u')
f = t**4+22*t**2-135
D = 4*f
B = -432*D**2
q = t**2-4*t+7
X = 4*q*(t**2+27)
Y = 8*(t**2+27)*(t**4-6*t**3+30*t**2-98*t+81)
A = (X, Y)
Ab = tuple(z.subs(t, -t) for z in A)
V = (f+1024, (t**2+11)*(f-2048))
fu = u**2+22*u-135
R = (u**3+u**2-53*u+243)/(u*(u-5))
H = s.factor(((2*u+22)*R+3*fu*s.diff(R,u))/5)
W = (s.factor(f*R.subs(u,t**2)/4), s.factor(t*H.subs(u,t**2)*f/8))

def zero(z):
    return s.cancel(z) == 0

def add(P, Q):
    x,y = P
    v,w = Q
    slope = (w-y)/(v-x)
    nx = s.factor(slope**2-x-v)
    ny = s.factor(slope*(x-nx)-y)
    return nx,ny

def roots(P):
    x,y = P
    return s.factor((y-36*D)/(6*x)), s.factor((y+36*D)/(6*x))

def differential(P):
    x,y = P
    return s.factor((3*f*s.diff(x,t)-2*x*s.diff(f,t))/(6*y))

assert zero(u*H**2-fu*R**3+442368)
for P in [A, Ab, V, W]:
    assert zero(P[1]**2-P[0]**3-B)
for P,Q in [(add(A,Ab),V),(add(A,(Ab[0],-Ab[1])),W)]:
    assert all(zero(a-b) for a,b in zip(P,Q))
lr,ur = roots(A)
assert zero(lr-(t**4-6*t**3+12*t**2-98*t+171)/(3*q))
assert zero(ur-(t**4-6*t**3+48*t**2-98*t-9)/(3*q))
for P in [A,Ab,V,W]:
    l,r=roots(P)
    assert zero(r**3-l**3-D)
diffs = {name:str(differential(P)) for name,P in [('A',A),('Ab',Ab),('V',V),('W',W)]}
assert zero(differential(A)+differential(Ab)-differential(V))
assert zero(differential(A)-differential(Ab)-differential(W))
assert s.degree(differential(V),t)==1
assert s.degree(differential(W),t)==0

def rational_value(z, value):
    p=s.cancel(z.subs(t,value))
    n,d=p.as_numer_denom()
    assert n.is_Integer and d.is_Integer
    return Fraction(int(n),int(d))

def specialize(points, value):
    ans=[[rational_value(z,value) for z in roots(P)] for P in points]
    gap=rational_value(D,value)
    assert all(a>0 and b>0 and b**3-a**3==gap for a,b in ans)
    assert len({z for pair in ans for z in pair})==6
    return {'t':value,'gap':str(gap),'rows':[[str(z) for z in row] for row in ans]}

positive=specialize([A,Ab,V],15)
assert positive['rows']==[['2648/43','3308/43'],['6268/73','6928/73'],['144286/10587','643246/10587']]
trace_two=specialize([V,add(V,W),add(V,(W[0],-W[1]))],15)

# The degree computations concern maps from w^3=f to the constant curve.
# X_const = X/w^2.  At a finite branch, v(w)=1 and v(t-t0)=3.
# At infinity v(t)=-3 and v(w)=-4.  These give the listed pole orders.
assert s.gcd(f,s.diff(f,t))==1
assert s.rem(X,t**2-5,t)!=0 and s.gcd(X,t**2-5)==1
assert s.rem(X,t**2+27,t)==0
assert s.degree(X,t)==4
degrees={
    'A':{'infinity_pole':4,'finite_poles':[2,2],'map_degree':4},
    'Ab':{'infinity_pole':4,'finite_poles':[2,2],'map_degree':4},
    'V':{'quotient_degree':2,'isogeny_degree':3,'map_degree':6},
    'W':{'infinity_pole':10,'finite_poles':[2,2,2,2,2],'map_degree':10},
}
for name in ['A','Ab','W']:
    d=degrees[name]
    assert d['infinity_pole']+sum(d['finite_poles'])==2*d['map_degree']
gram=[[4,-1],[-1,4]]
receipt={
    'status':'all exact identities and both six-root specializations passed',
    'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'curve':'w^3=t^4+22t^2-135',
    'direct_gap':'4(t^4+22t^2-135)',
    'constant_weierstrass_coefficient':-6912,
    'differential_coefficients_times_dt_over_w_squared':diffs,
    'map_degrees':degrees,
    'degree_pairing_on_A_Ab':gram,
    'basis_saturation_argument':'rational equivariant differential space has dimension two; parity eigenspaces are cyclic; degrees6 and10 squarefree make V,W primitive; A,Ab realize precisely the same-parity half-lattice',
    'positive_symmetric_source':positive,
    'positive_trace_two_source':trace_two,
    'full_nine_root_witness':False,
    'official_lean_checker':None,
}
target=Path(__file__).with_suffix('.json')
target.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
