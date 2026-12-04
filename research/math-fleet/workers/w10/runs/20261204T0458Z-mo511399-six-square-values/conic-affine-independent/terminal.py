"""Check published final eliminants and the geometric discriminant factors."""
import json,itertools
import sympy as s
from pathlib import Path
here=Path(__file__).resolve().parent
src=here.parent/'checkpoint-conic'/'elliptic-search'
k,v,r,q=s.symbols('k v r q')
A=(k*k-2*k-1)*v+k*k-1
B=k*k*v*v+(k*k-1)*v-2*k-2
D=s.expand(A*A-4*B);D0=s.factor(D.subs(v,0))
assert s.factor(s.discriminant(D,v)-128*k*(k-1)*(k+1)**2)==0
assert s.factor(s.Poly(D,v).LC()-(k-1)*(k+1)*(k*k-4*k-1))==0
assert s.factor(D0-(1+k)*((1-k)**2*(1+k)+8))==0
P=1/k**2;Q=(1+k)/(1-k);Z=-(k+2)/k
u=(v-1)*(1-k)/(1+k)-1
t=k*k*u-(1-k)**2
assert s.cancel(s.rem((r-t)*(r+v)**2-4*(r+1)*(v*r+1),r*r+A*r+B,r))==0
assert s.cancel(1+v*(t+1)-(1+k*k*(1-k)/(1+k)*v*(v-Z)))==0
fibers={1:[-1,-2*k*k+2*k+3],Z:[-1,-3-2/k],P:[-k*k,(2*k+1)/k**2]}
for t,rs in fibers.items():
    for rv in rs:assert s.factor((r*r+A*r+B).subs({r:rv,v:t}))==0
assert s.factor(D.subs(v,Q)-16*Q)==0
j=A.subs(v,0)/2
xc=s.cancel((4*((q*v+j)**2-B+(2*q*v+2*j-A)*r)/D0-1)/v)
alpha,beta=xc.subs(r,0),s.diff(xc,r)
N=s.cancel((1+alpha)**2-A*(1+alpha)*beta+B*beta**2)
T=s.factor_list(s.fraction(s.factor(s.discriminant(N,v)/beta**2))[0])
assert sum(s.degree(t,q)==4 for t,e in T[1])==1
for t,e in T[1]:
    if s.degree(t,q)!=4:
        assert s.degree(t,q)==0 and not [a for a in s.ground_roots(t,k) if 0<abs(a)<1]
two=s.resultant(s.fraction(s.factor(N.subs(v,0)))[0],s.fraction(s.factor(N.subs(v,Z)))[0],q)
arch=s.sympify(json.loads((src/'conic-bsquare-twozero.json').read_text())['resultant'])
assert not s.factor(two/arch).free_symbols
count=0; survivors=[]
for fn in sorted(src.glob('conic-*.json')):
    a=json.loads(fn.read_text());a=a if isinstance(a,list) else [a]
    useq=fn.name in ['conic-Q-lines.json','conic-onepole-Q.json','conic-pair-IQ.json','conic-pair-PQ.json']
    par=q if useq else k
    for row in a:
        if row.get('generic_square'):
            z=s.sympify(row['x']);assert s.factor(z-r)==0 or s.factor(z+A+r)==0
            survivors.append(str(z));continue
        expr=next(s.sympify(row[key]) for key in ('resultant','G','quartic_gcd','quadratic_discriminant') if key in row and s.sympify(row[key])!=0)
        num,den=s.fraction(s.factor(expr))
        relevant=lambda P:[t for t in s.Poly(P,par).ground_roots() if (t>0 and t!=1 if useq else 0<abs(t)<1)]
        assert not relevant(num) and not relevant(den),(fn,row,relevant(num),relevant(den))
        count+=1
assert len(survivors)==2
out=dict(nonzero_terminal_constraints=count,generic_survivors=survivors,tangent_leftover_factor=str(s.factor(s.discriminant(N,v)/beta**2)),middle_square_two_zero_resultant_recomputed=True)
(here/'terminal-review.json').write_text(json.dumps(out,indent=2)+'\n');print(count,'terminal eliminants')
