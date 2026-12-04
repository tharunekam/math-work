"""Complete low-degree polynomial sections after two specified quadratic base changes."""
import itertools
import json
from math import isqrt
import sympy as s

v = s.symbols("v")
def poly(f):
    return s.Poly(f, v, domain=s.QQ)

def sq(q):
    q = s.Rational(q)
    if q < 0:
        return None
    n, d = isqrt(int(q.p)), isqrt(int(q.q))
    return s.Rational(n,d) if n*n == q.p and d*d == q.q else None

def square_roots_at_prime(h, h0, f, e):
    """Roots of h*U^2=h0 mod f^e, with rational polys f linear or 4v²+3."""
    fr = (poly(h0)*s.invert(h, f)).rem(f)
    assert fr.degree() == 0
    q = fr.LC()
    t = sq(q)
    roots = []
    if t is not None:
        roots.extend([poly(t), poly(-t)])
    if f.degree() == 2:
        assert f.monic() == poly(v*v+s.Rational(3,4))
        t = sq(-4*q/3)
        if t is not None:
            roots.extend([poly(t*v), poly(-t*v)])
    final = []
    for r in roots:
        for j in range(1,e):
            m = f**j
            g = (poly(h0)-h*r**2).exquo(m)
            r += m * (g*s.invert(2*h*r,f)).rem(f)
        assert (h*r**2-poly(h0)).rem(f**e).is_zero
        final.append(r)
    return final

def rational_square(f):
    if f.is_zero:
        return True
    const, factors = s.factor_list(f)
    return sq(const) is not None and all(e%2==0 for _,e in factors)

def strings(f):
    return str(f.as_expr())

def classify(n,v0,limit=5):
    a=poly(2*n+1); b=2*a*a-poly(1); c=poly(n*(4*n+3)**2)
    cf = c.factor_list()[1]
    dis = ((c-a)*(c-b)).factor_list()[1]
    rows=[]; answers={}
    for masks in itertools.product([0,1],repeat=len(dis)):
        h=poly(1)
        for bit,(f,_) in zip(masks,dis):
            if bit: h *= f
        h0=h.eval(v0)
        assert h0
        parts=[square_roots_at_prime(h,h0,f,e) for f,e in cf]
        stats={'H':strings(h),'component_root_counts':[len(z) for z in parts],'normalized_representatives':0,'within_degree':0,'candidates':[]}
        for components in itertools.product(*parts):
            u=poly(0)
            for (f,e),u_i in zip(cf,components):
                mod=f**e; complement=c.exquo(mod)
                u+=complement*(u_i*s.invert(complement,mod)).rem(mod)
            u=u.rem(c)
            if u.eval(v0)!=1: continue
            stats['normalized_representatives']+=1
            x=(h*u**2-poly(h0)).exquo(c).mul_ground(1/h0)
            if x.degree()>limit: continue
            stats['within_degree']+=1
            f=(poly(1)+a*x)*(poly(1)+b*x)*(poly(1)+c*x)
            yes=rational_square(f)
            stats['candidates'].append({'x':strings(x),'whole_square':yes})
            if yes: answers[strings(x)]=s.factor(f.as_expr())
        rows.append(stats)
    for target in [poly(0),poly(1),poly(16*n*n-1)]:
        assert strings(target) in answers
    return {'base_change':str(n),'degree_limit':limit,'torsion_difference_factorization':[[strings(f),e] for f,e in dis],
            'c_factorization':[[strings(f),e] for f,e in cf],'v0':v0,'classes':rows,
            'sections':{x:str(f) for x,f in answers.items()}}
if __name__=='__main__':
    results=[classify(v*v,0),classify(v*v-1,1)]
    print(json.dumps(results,indent=2))
