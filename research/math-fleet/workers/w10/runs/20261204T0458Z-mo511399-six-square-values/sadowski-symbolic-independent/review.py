"""Independent specialization, sign, Bezout, and quadratic-divisor checks of the frozen certificates."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,comb
import hashlib,json
import sympy as sp
base=Path(__file__).resolve().parent.parent/'sadowski-symbolic'
T=sp.symbols('t')
POL=33*T*T+46*T+17
Cfun=12*T*T+19*T+8
P=lambda x: sp.Poly(x,T,domain=sp.QQ)
def shifted_positive(z):
    a=list(reversed(P(z).all_coeffs()))
    coeff=[sum(a[i]*comb(i,k) for i in range(k,len(a))) for k in range(len(a))]
    return coeff[0]>0 and all(c>=0 for c in coeff)
def operators(t,s):
    b=12*t+7;c=12*t*t+19*t+8;delta=b*c
    e2=delta*(1+b+c); e1=b+c+delta
    # Monic X=delta*x, Y=delta*y, cubic (X+b)(X+c)(X+delta).
    def pt(x,y):
        X,Y=delta*F(x),delta*F(y)
        assert Y*Y==(X+b)*(X+c)*(X+delta)
        return X,Y
    def plus(p,q):
        if p is None:return q
        if q is None:return p
        x,y=p;z,w=q
        if x==z and y==-w:return None
        m=(w-y)/(z-x) if x!=z else (3*x*x+2*e1*x+e2)/(2*y)
        u=m*m-e1-x-z
        return u,m*(x-u)-y
    def neg(p):
        if p is None:return None
        return p[0],-p[1]
    A=pt(0,1);B=pt(4*t+1,96*t**3+152*t*t+76*t+12)
    G=pt(F(21*t+13+3*s,2),F(972*t**3+2043*t*t+1458*t+351+(180*t*t+249*t+87)*s,2))
    tor=[None,(-F(delta),F(0)),(-F(c),F(0)),(-F(b),F(0))]
    def xcoord(v,j):
        acc=tor[j]
        for power,base in zip(v,[A,B,G]):
            for _ in range(abs(power)):acc=plus(acc,base if power>0 else neg(base))
        assert acc is not None
        return acc[0]/delta
    return xcoord
ts=[4,47,9932]; pts={(t,s):operators(t,s) for t in ts for s in (isqrt(int(POL.subs(T,t))),-isqrt(int(POL.subs(T,t))))}
def parser(v):return sp.sympify(v,locals={'t':T})
def fhash(p):return hashlib.sha256(p.read_bytes()).hexdigest()
checks=Counter(); buckets={}; checked_cands={}
for label in ['low','width3']:
    source=json.loads((base/(label+'-sections.json')).read_text());report=json.loads((base/(label+'-integrality.json')).read_text())['records']
    assert len({r['section'] for r in report})==len(report)==len(source)
    bins=Counter()
    for row in report:
        key=row['section'];r=source[key];kind=row['classification'];bins[kind]+=1
        v,j=key.split(':');v=list(map(int,v.split(',')));j=int(j)
        A,B,Q0,N,Q=[parser(r[k]) for k in ['integer_A','integer_B','original_denominator','necessary_numerator','necessary_denominator']]
        X0,X1=parser(r['a']),parser(r['b'])
        assert sp.cancel(A/Q0-X0)==sp.cancel(B/Q0-X1)==0
        norm=A*A-POL*B*B
        assert sp.cancel(N*Q0-norm*Q)==0
        for (tt,ss),op in pts.items():
            x=sp.Rational(A.subs(T,tt)+ss*B.subs(T,tt),Q0.subs(T,tt))
            assert F(int(x.p),int(x.q))==op(v,j)
            checks['monic_group_law_specializations']+=1
        if kind.startswith('both conjugate'):
            assert all(shifted_positive(z) for z in [Q0,-A,norm]);checks['global_negative']+=1
        elif kind.startswith('finite'):
            R=int(r['resultant']);U,V,g=sp.gcdex(P(N),P(Q))
            assert g==P(1) and P(R)==U*P(N)*R+V*P(Q)*R
            assert all(a.q==1 for a in (U*R).all_coeffs()+(V*R).all_coeffs())
            checks['integral_bezout']+=1
            # All nine necessary denominators have C(t) as an integer polynomial factor.
            quo,rem=sp.div(sp.Poly(Q,T,domain=sp.ZZ),sp.Poly(Cfun,T,domain=sp.ZZ),domain=sp.ZZ)
            assert rem.is_zero
            assert all(v.is_Integer for v in quo.all_coeffs())
            factors=sp.factorint(abs(R));assert all(sp.isprime(p) for p in factors)
            cands=set()
            for d in sp.divisors(abs(R)):
                # C(t)=d => 24t+19 = sqrt(48d-23).
                d=int(d);k=48*d-23;u=isqrt(k)
                if u*u==k and (u-19)%24==0 and u>19:
                    tt=(u-19)//24;q=int(Q.subs(T,tt))
                    if q and R%q==0:cands.add(tt)
            assert sorted(cands)==list(map(int,row['positive_integer_t_candidates']))
            assert all(isqrt(int(POL.subs(T,tt)))**2!=int(POL.subs(T,tt)) for tt in cands)
            assert sp.polys.polytools.count_roots(P(Q0),1,sp.oo)==0
            checked_cands[label+':'+key]=sorted(cands)
        elif kind.startswith('identically'):
            expected=[(T,0),(4*T+1,0),((21*T+13)/2,sp.Rational(3,2)),((21*T+13)/2,-sp.Rational(3,2)),((16*T*T+20*T+5)*(144*T**3+276*T*T+157*T+24),0),(0,0)]
            assert any(sp.cancel(X0-y)==sp.cancel(X1-z)==0 for y,z in expected)
            checks['known_generic_coordinate']+=1
        else:
            assert kind=='unresolved: necessary denominator constant' and P(Q).degree()==0
            checks['unresolved']+=1
    buckets[label]=dict(bins)
out={'sha256':{f.name:fhash(f) for f in sorted(base.iterdir()) if f.is_file() and f.suffix in ['.py','.json'] and f.name in ['norm_sections.py','solve_denominators.py','low-sections.json','low-integrality.json','width3-sections.json','width3-integrality.json']},'classes':buckets,'checks':dict(checks),'specializations_t_and_both_signs':ts,'finite_candidates':checked_cands,'result':'No new positive integer input on the 20 listed low charts at any positive integral Pell parameter. The listed 56 width-three charts have 23 unresolved constant necessary denominators. No assertion about the full group or MO511399.'}
p=Path(__file__).with_name('receipt.json');p.write_text(json.dumps(out,indent=2)+'\n');print(out['checks'],fhash(p))
