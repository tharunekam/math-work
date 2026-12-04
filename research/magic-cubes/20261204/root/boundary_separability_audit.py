"""Independent SymPy resultants for cyclic-source boundary separability.

This uses rational coefficient polynomials and an algebraic number field,
not the author's PARI resultants or nfroots implementation.
"""
from pathlib import Path
import hashlib
import json
import sympy as s

x,w=s.symbols('x w')
D=1-x**3
def chord(Z,H,K,U,z):
    return s.expand(Z**3*U**3-3*Z*K**2*U**2+3*D*Z**2*K*U+H**3*z-D*K**3)
def rational_roots(poly):
    poly=s.Poly(poly,w,domain=s.QQ)
    _,factors=poly.factor_list()
    roots=[]
    for factor,exponent in factors:
        if factor.degree()==1:roots.append(str(-factor.nth(0)/factor.nth(1)))
    return sorted(roots,key=lambda z:s.Rational(z))

def coefficient_poly(expr, field):
    # Build the coefficient ring explicitly: SymPy's expression converter
    # does not coerce all mixed sqrt(-3),w expressions into that ring.
    ring=field.poly_ring(w)
    d={}
    for (ix,iw),c in s.Poly(expr,x,w,domain=s.EX).terms():
        d.setdefault((ix,),{})[(iw,)]=field.from_sympy(c)
    return s.Poly.from_dict({ix:ring.ring.from_dict(v) for ix,v in d.items()},x,domain=ring)

Z=3*x*(x**6-x**3+1)
H=x**9+3*x**6-6*x**3+1
K=x**9-6*x**6+3*x**3+1
f=chord(Z,H,K,w,8*w**3-6*w**2)
p=coefficient_poly(f,s.QQ)
print('starting trace3 target discriminant',flush=True)
dis=p.discriminant().as_expr()
roots=rational_roots(dis)
assert p.degree()==30 and p.LC()==1 and roots==['0','1/4','1']
out={'trace3_target':{'degree':30,'leading':str(p.LC()),'rational_discriminant_roots':roots}}
print('trace3 target passed',flush=True)
Z=1+x**3;H=x**4-2*x;K=1-2*x**3
for phase in [0,1]:
    om=1 if phase==0 else (-1+s.sqrt(-3))/2
    field=s.QQ if phase==0 else s.QQ.algebraic_field(s.sqrt(-3))
    f=chord(Z,H,K,om*w,27*w**3-9*w**2)
    p=coefficient_poly(f,field)
    print('starting trace2 target phase',phase,flush=True)
    lead=p.LC();dis=p.discriminant().as_expr()
    def rational_part_gcd(expr):
        if phase==0:return s.Poly(expr,w,domain=s.QQ).as_expr()
        pp=s.Poly(expr,w,extension=s.sqrt(-3))
        a=[];b=[]
        for i in range(pp.degree()+1):
            z=s.expand(pp.nth(i))
            a.append(s.expand_complex(z).as_real_imag()[0])
            b.append(s.simplify(s.expand_complex(z).as_real_imag()[1]/s.sqrt(3)))
        aa=sum(z*w**i for i,z in enumerate(a));bb=sum(z*w**i for i,z in enumerate(b))
        return s.gcd(s.Poly(aa,w,domain=s.QQ),s.Poly(bb,w,domain=s.QQ)).as_expr()
    rr=rational_roots(rational_part_gcd(dis))
    lr=rational_roots(rational_part_gcd(lead))
    expected=['0','1/9','4/9','2/3','1'] if phase==0 else ['0','1/9','4/9']
    assert p.degree()==12 and rr==expected
    assert lr==(['2/3'] if phase==0 else [])
    out['trace2_target_phase'+str(phase)]={'degree':12,'leading_rational_roots':lr,'rational_discriminant_roots':rr}
    print('phase passed',phase,flush=True)
out.update(status='all independent discriminants passed',source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),full_root_solved=False)
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
