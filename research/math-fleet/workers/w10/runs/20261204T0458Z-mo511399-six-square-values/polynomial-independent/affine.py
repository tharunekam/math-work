"""Independent affine elimination using squarefree root assignments in variable v=b."""
from pathlib import Path
import json
import sympy as s

k,r,v=s.symbols('k r v')
P=1/k**2
Q=(1+k)/(1-k)
Z=-(k+2)/k
m=k**2*(1-k)/(1+k)
places={'O':0,'I':1,'P':P,'Q':Q,'Z':Z}
C=1+m*v*(v-Z)
def num(p):
    return s.cancel(p).as_numer_denom()[0]
def linroots(p,z):
    return list(s.Poly(p,z).ground_roots())
def equations(A,B,Cp):
    # 1+x=rA, so elementary square conditions for factors 1+vx, 1+cx
    x=r*A-1
    out=[]
    for p,divisor in [(1+v*x,B),(1+C*x,Cp)]:
        quot,rem=s.div(p,divisor,v)
        out.extend(num(co) for co in s.Poly(rem,v).all_coeffs() if num(co)!=0)
        if s.degree(quot,v)==2:out.append(num(s.discriminant(quot,v)))
        else:assert s.degree(quot,v)==0
    return out
def work():
    rows=[]
    for a,bs,cs in [('O','','O'),('O','PQ','OPQ'),('Z','','Z'),('Z','PQ','ZPQ'),('I','IP','P'),('I','IQ','Q')]:
        A=v-places[a]; B=s.prod(v-places[t] for t in bs);Cp=s.prod(v-places[t] for t in cs)
        eq=equations(A,B,Cp)
        candidates=[]; generic=False;excl=None
        if bs:
            # Constant term of 1+v x = r B determines r.
            rv=s.cancel(1/B.subs(v,0)); es=[num(p.subs(r,rv)) for p in eq]
            excl=s.factor(s.gcd_list(es));generic=excl==0
            if generic:candidates=[(None,rv)]
            else:candidates=[(q,rv.subs(k,q)) for q in linroots(excl,k) if 0<abs(q)<1]
        else:
            # The first and second discriminants constrain r.
            assert len(eq)==2
            excl=s.factor(s.resultant(eq[0],eq[1],r))
            for q in linroots(excl,k):
                if 0<abs(q)<1:
                    rr=s.gcd_list([p.subs(k,q) for p in eq])
                    candidates.extend((q,rv) for rv in linroots(rr,r) if rv!=0)
        survivors=[]
        for q,rv in candidates:
            z=s.factor(rv*A-1)
            if q is not None:z=s.factor(z.subs(k,q))
            sq=(1+z)*(1+v*z)*(1+C*z)
            sq=s.factor(sq if q is None else sq.subs(k,q))
            n,den=s.fraction(sq)
            fac=[s.factor_list(p,*(v,k) if q is None else (v,)) for p in (n,den)]
            assert all(e%2==0 for _,terms in fac for _,e in terms)
            lc=s.Rational(fac[0][0],fac[1][0])
            assert lc>0 and all(s.integer_nthroot(p,2)[1] for p in lc.as_numer_denom())
            survivors.append({'k':str(q) if q is not None else 'all','x_v':str(z)})
        rows.append(dict(label=[a,bs,cs],eliminant=str(excl),generic=generic,sections=survivors))
    return rows

if __name__=='__main__':
    data=work()
    u=s.symbols('u');vmap=1+(1+k)/(1-k)*(u+1)
    got=set()
    for row in data:
        for z in row['sections']:
            q=s.Rational(z['k']) if z['k']!='all' else k
            x=s.factor(s.sympify(z['x_v']).subs(v,vmap).subs(k,q))
            got.add((q,x))
    want={(k,u),(k,s.factor(k**2*u-(1-k)**2)),(s.Rational(-3,5),s.factor((u-11)/16)),(s.Rational(4,5),s.factor((9*u+6)/4))}
    assert got==want,(got,want)
    (Path(__file__).with_name('affine-replay.json')).write_text(json.dumps(data,indent=2)+'\n')
    print('six admissible degree-one allocations, four sections')
