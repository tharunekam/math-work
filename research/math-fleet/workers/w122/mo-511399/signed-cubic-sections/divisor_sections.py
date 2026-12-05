"""Find every possible integral parameter via a common factor of the x² and x coefficients."""
from fractions import Fraction as F
from pathlib import Path
from math import lcm,prod,isqrt
from itertools import product
import sympy as s,json,sys
from finite_residuals import ev,rational_roots
from symbolic_cubics import families,t,vec
root=Path(__file__).resolve().parent
poly=lambda a:s.Poly.from_list(list(reversed(a)),t,domain=s.QQ)
def divisors_cert(g,c):
    u,v,r=s.gcdex(g,c)
    assert r==s.Poly(1,t,domain=s.QQ)
    N=lcm(*(int(z.q) for z in [*u.all_coeffs(),*v.all_coeffs()]))
    U=s.Poly(u.as_expr()*N,t,domain=s.ZZ);V=s.Poly(v.as_expr()*N,t,domain=s.ZZ)
    assert (U*g+V*c).as_expr()==N
    fac={int(q):int(e) for q,e in s.factorint(N).items()};assert prod(q**e for q,e in fac.items())==N and all(s.isprime(q) for q in fac)
    ds=[prod(v) for v in product(*(tuple(p**j for j in range(e+1)) for p,e in fac.items()))]
    ks=set()
    for d in ds:
        for sig in (-1,1):
            ks.update(int(z) for z,m in (g-sig*d).ground_roots().items() if z.is_Integer)
    return dict(g=vec(g.as_expr()),U=vec(U.as_expr()),V=vec(V.as_expr()),N=N,factors=fac,ks=sorted(ks))
def run(name):
    lo=2 if name=='sadowski' else 3;a,xs=families(name)
    records=json.loads((root/f'interpolation-{name}.json').read_bytes());out=[];miss=[]
    for j,row in enumerate(records):
        if len(row['residual'])!=3:continue
        C,B,A=map(poly,row['residual']);common=s.gcd(A,B)
        opts=[]
        for f,m in s.factor_list(common)[1]:
            f=f.clear_denoms()[1].primitive()[1]
            if f.degree()>0 and s.gcd(f,C).degree()==0:
                v=divisors_cert(f,C);opts.append(v)
        if not opts:miss.append(j);continue
        z=min(opts,key=lambda p:(len([k for k in p['ks'] if k>=lo]),p['N'].bit_length(),len(p['g']),p['N']))
        points=[]
        for k in z['ks']:
            if k<lo:continue
            norms=[ev(p,k) for p in row['residual']]
            for x in rational_roots(norms):
                if x.denominator!=1:continue
                realA=[int(z.subs(t,k)) if hasattr(z,'subs') else z for z in a]
                y2=prod(1+c*x.numerator for c in realA);assert y2>=0 and isqrt(y2)**2==y2
                points.append([k,int(x),isqrt(y2)])
        out.append(dict(id=j,parameters=z,integral_points=points))
    (root/f'divisor-{name}.json').write_text(json.dumps(dict(name=name,cases=out,missing=miss),separators=(',',':'))+'\n')
    print(name,'cases',len(out),'missing',miss,'points',[(p['id'],p['integral_points']) for p in out if p['integral_points']],flush=True)
if __name__=='__main__':run(sys.argv[1])
