"""Independent symbolic and exact-rational verification of PELL-CHORDS.md."""
import sympy as s
from fractions import Fraction as Q
from math import isqrt,prod
import json
from pathlib import Path
U,V,z,x=s.symbols('U V z x')
A=5387*U**2+59*U*z-2*V*z;B=166*U**2-59*U*V+V**2-U*z;C=U*V
F=1+A*x+B*x*x+C*x**3;h=(195*U+z)/V
norm=z*z-12104*U*U-1
for d,e,t,u in [(19*U+V,-356*U-z,8,89),(19*U-V,34*U+z,4,17)]:
    assert s.expand(F-(d*x+e)**2-C*(x-h)*(x-t)*(x-u))==-norm
assert s.cancel((19*U+V)*h-356*U-z-((19*U-V)*h+34*U+z))==0
P=x**3-A*x*x+B*x-C
for a,expected in [(1,72900),(2,958545)]:
    disc=s.discriminant(P.subs(x,a),V)
    assert s.rem(disc-expected*U*U,norm,z)==0
assert s.rem(P.subs({x:1,V:-z-105*U}),norm,z)==0
assert s.rem(P.subs({x:1,V:-z+165*U}),norm,z)==0
assert 979**2<958545<980**2
lo=Q(5500909,50000);hi=Q(6051,55);rmax=Q(5041,1000)
assert lo*lo<12104<hi*hi and (59*hi-5387)/(2*hi-1)==Q(60724,12047)<rmax
assert rmax-59+(166+lo)/rmax==Q(56491,71000)>Q(47,60)
assert 12106*lo-1331880==Q(2177,25000)>0
assert all((110*u)**2<12104*u*u+1<(110*u+1)**2 for u in range(1,55))
assert 6051**2-12104*55**2==1
bq=s.expand((x*x-(A-1)*x+C).subs(V,-z-105*U))
assert s.rem(bq.subs(x,45)-(1980-12106*U*z-1331880*U*U),norm,z)==0
assert s.rem(bq.subs(x,46)-(2070-225*U*(6051*U+55*z)),norm,z)==0
seed={U:55,V:276,z:-6051};abc=[int(v.subs(seed))for v in [A,B,C]]
assert abc==[332,15511,15180]
assert s.factor(P.subs(seed))==(x-276)*(x-55)*(x-1)
# General discriminant derivation, independently treating S_i, P_i as symbols.
a,K,u,g,S1,S2,P1,P2=s.symbols('a K u g S1 S2 P1 P2')
F1=1+S1*a+P1*a*a;F2=1+S2*a+P2*a*a
quad=a*(g*K+((P1-P2)*a+S1-S2)*u)**2-4*g*u*K*F1
assert s.expand(s.discriminant(quad,K)-16*g*g*u*u*F1*F2)==0
# Direct seed complement enumeration in integer arithmetic, with rational slopes.
h=Q(779,46);k=Q(406725,46);A0,B0,C0=abc;Fp=A0+2*B0*h+3*C0*h*h
N=256
assert N>=2*abs(h)+2 and C0*N*N>=8*abs(Fp) and C0*N>=B0 and C0*N**3>1024*k*k
pairs=set();slopes=[1,55,276]
for t in range(1,N):
    y2=prod(1+a*t for a in slopes);y=isqrt(y2)
    if y*y!=y2:continue
    for yy in (y,-y):
        d=(yy-k)/(t-h);v=d*d/C0-Q(B0,C0)-h-t
        if v>0 and v.denominator==1 and v!=t:
            vv=int(v);y2=prod(1+a*vv for a in slopes);assert isqrt(y2)**2==y2
            pairs.add(tuple(sorted((t,vv))))
assert pairs=={(4,17),(8,89),(17,4870844)}
r={'symbolic_chord_identities':2,'root_discriminants':[72900,958545],'general_discriminant_identity':True,'rational_bounds':True,'U_below_55_excluded':54,'seed_ABC':abc,'seed_h':str(h),'seed_k':str(k),'complete_complements':sorted(pairs),'smaller_mark_exclusive_bound':N,'full_MO_solution':False}
Path(__file__).with_name('pell-review.json').write_text(json.dumps(r,indent=2)+'\n');print(r)
