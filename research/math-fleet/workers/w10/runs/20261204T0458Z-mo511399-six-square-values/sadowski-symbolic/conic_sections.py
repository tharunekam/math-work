"""Exact rational parametrization of unresolved Sadowski section coordinates.

The resulting necessary homogeneous denominator bounds are research certificates;
no full solution of the original problem is asserted.
"""
import json,math,sys,time
from pathlib import Path
import sympy as S
from sympy.polys.fields import field
from sympy.polys.domains import QQ
import norm_sections as ns

V,v=field('v',QQ)
tv=(4*v*v-54*v+178)/(v*v-33)
sv=(-27*v*v+310*v-891)/(v*v-33)
assert sv*sv==33*tv*tv+46*tv+17
def subpoly(p):
    r=V(0)
    for i in range(p.degree(),-1,-1):r=r*tv+p.get((i,),QQ(0))
    return r
def subfrac(p):return subpoly(p.numer)/subpoly(p.denom)
def as_integer_pair(x):
    n,q=x.numer.as_expr(),x.denom.as_expr();z=S.Symbol('v')
    cs=S.Poly(n,z,domain=QQ).all_coeffs()+S.Poly(q,z,domain=QQ).all_coeffs()
    lcm=S.ilcm(*[c.q for c in cs]);n=S.Poly(n*lcm,z,domain=S.ZZ);q=S.Poly(q*lcm,z,domain=S.ZZ)
    g=math.gcd(*(int(c) for c in n.all_coeffs()+q.all_coeffs()))
    n=n.exquo_ground(g);q=q.exquo_ground(g)
    if q.LC()<0:n=-n;q=-q
    return n,q
def reverse(p,d):
    z=p.gens[0];return S.Poly.from_dict({(d-i[0],):c for i,c in p.as_dict().items()},z,domain=S.ZZ)
def record(a,b):
    x=subfrac(a)+subfrac(b)*sv;n,q=as_integer_pair(x);z=n.gens[0];d=max(n.degree(),q.degree())
    assert S.gcd(n,q).degree()==0
    rn,rq=reverse(n,d),reverse(q,d);assert S.gcd(rn,rq).degree()==0
    r0=int(S.resultant(n,q));r1=int(S.resultant(rn,rq));assert r0 and r1
    bound=S.ilcm(abs(r0),abs(r1))
    factors=S.factor_list(q.as_expr(),z)
    return {'numerator':str(n.as_expr()),'denominator':str(q.as_expr()),'common_degree':d,
            'infinity_power':d-q.degree(),'denominator_content':str(factors[0]),
            'denominator_factors':[[str(f),int(e)] for f,e in factors[1]],
            'resultant_zero_chart':str(r0),'resultant_infinity_chart':str(r1),
            'necessary_homogeneous_denominator_bound':str(bound),
            'bound_bits':int(bound).bit_length()}

if __name__=='__main__':
    folder=Path(__file__).resolve().parent;out=Path(sys.argv[1])
    unresolved={r['section'] for r in json.loads((folder/'width3-integrality.json').read_text())['records'] if r['classification'].startswith('unresolved')}
    sections=json.loads((folder/'width3-sections.json').read_text());ans=json.loads(out.read_text()) if out.exists() else {}
    for key in sorted(unresolved):
        if key in ans:continue
        row=sections[key];a=ns.F.from_expr(S.sympify(row['a']));b=ns.F.from_expr(S.sympify(row['b']))
        r=record(a,b);ans[key]=r;out.write_text(json.dumps(ans,indent=2)+'\n')
        print(key,'degree',r['common_degree'],'bound_bits',r['bound_bits'],'denominator_factors',r['denominator_factors'],flush=True)
