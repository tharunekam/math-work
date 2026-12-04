"""Independent exact identities for the second rational Picard twist."""
from pathlib import Path
from fractions import Fraction
import hashlib,json
import sympy as S

t=S.symbols('t'); f=(t*t-81)*(t*t+15); d=-12*f; c=2304*f*f
p=(4*(t-9)*(t-3)*(t*t+15),8*(t-9)*(t*t+15)*(t**3-9*t*t+21*t-81))
q=tuple(z.subs(t,-t) for z in p)
def add(P,Q):
    x,y=P;u,v=Q
    m=S.cancel((v-y)/(u-x))
    z=S.cancel(m*m-x-u)
    return z,S.cancel(m*(x-z)-y)
def equal(P,Q):
    return all(S.cancel(a-b)==0 for a,b in zip(P,Q))
def iso(P):
    x,y=P
    return S.cancel(x+4*c/x**2),S.cancel(y*(1-8*c/x**3))
def on(P,B):
    x,y=P
    return S.cancel(y*y-x**3-B)==0
assert on(p,c) and on(q,c)
v=(f,(t*t-33)*f)
assert equal(add(p,q),v)
u=S.symbols('u');s=-3
r=(u**3+s*u*u-53*s*s*u+243*s**3)/(u*(u-5*s))
h=S.cancel(((2*u+22*s)*r+3*(u*u+22*s*u-135*s*s)*S.diff(r,u))/5)
w=(S.cancel(f*r.subs(u,t*t)/36),S.cancel(t*f*h.subs(u,t*t)/216))
assert equal(add(p,(q[0],-q[1])),w)
A,B,V,W=map(iso,(p,q,v,w))
assert all(on(P,-432*d*d) for P in (A,B,V,W))
assert equal(add(A,B),V) and equal(add(A,(B[0],-B[1])),W)
def roots(P):
    x,y=P
    return S.cancel((y-36*d)/(6*x)),S.cancel((y+36*d)/(6*x))
rows=[roots(P) for P in (A,B,V)]
assert all(S.cancel(r[1]**3-r[0]**3-d)==0 for r in rows)
values=[[S.Rational(z.subs(t,27)) for z in r] for r in rows]
den=S.ilcm(*[z.q for r in values for z in r])
ints=[[int(z*den) for z in r] for r in values]
common=S.igcd(*[z for r in ints for z in r])
ints=[[int(z//common) for z in r] for r in ints]
assert ints==[[785606103495,588857490855],[1128949050186,1050175353186],[656934498470,141593832830]]
flat=[z for r in ints for z in r]
assert min(flat)>0 and len(set(flat))==6
gaps=[r[1]**3-r[0]**3 for r in ints]
assert len(set(gaps))==1
out={'scope':'Second Picard twist identities and positive six-root strip; no full nine-root witness',
     'symbolic_raw_curve':True,'raw_parity_sums':True,'direct_isogeny_and_parity':True,
     'direct_cube_gaps':True,'t':27,'primitive_integer_strip':ints,
     'integer_common_cube_difference':gaps[0],'sympy_version':S.__version__,
     'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
