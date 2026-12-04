#!/usr/bin/env python3
"""Derive the residual quartic and independently isolate its square class."""
import json
from pathlib import Path
import sympy as s

here = Path(__file__).resolve().parent
a, b, c, x, t = s.symbols('a b c x t')
q = lambda r: r * (r*r*x*x + 3*r*x + 3)
F = ((a*a-a*b+a*c+b*b-2*b*c+c*c)*t**4
     + 3*(a-b-c)*(a-b+c)*(t**3+t)
     + (4*a*a-10*a*b+a*c+4*b*b+b*c+4*c*c)*t*t
     + a*a-a*b-2*a*c+b*b+b*c+c*c)
assert s.expand(s.resultant(b*q(1)-a*q(t), c*q(1)-a*q(t+1), x)-9*a*a*t*t*F) == 0
discriminant = s.discriminant(F, t)
H = s.cancel(discriminant/(36*c*c*(a-b)**2))
P = s.Poly(H, a, b, c)
assert P.total_degree() == 8 and all(sum(exponent) == 8 for exponent, _ in P.terms())
assert s.expand(discriminant - (6*c*(a-b))**2 * H) == 0
terms = [[int(coefficient), *exponent] for exponent, coefficient in P.terms()]
(here/'quartic_discriminant_audit.json').write_text(json.dumps({
    'resultant_identity_verified': True,
    'discriminant_identity': 'disc(F) = (6*c*(a-b))^2 * H(a,b,c)',
    'homogeneous_degree_of_H': 8,
    'terms_coefficient_a_b_c': terms,
    'root_solved': False,
    'lean_checker_pass': False}, indent=2)+'\n')
program = r'''\\ Independent cubed-parameter reconstruction, no old root/cover routines.
default(parisizemax,768000000);
terms=TERMS;
cube_double(v)={my(A=v[1],B=v[2]);[B*(2*A-B)^3/(A+B)^3,A*(2*B-A)^3/(A+B)^3]};
v=Mod(1,103)*[1,z];rows=[v];
for(j=1,4,v=cube_double(v);if(j%2==0,rows=concat(rows,[v])));
{for(column=1,2,for(negative=1,3,
  my(other=select(i->i!=negative,[1,2,3]));
  my(v=[1/rows[other[1]][column],1/rows[other[2]][column],1/rows[negative][column]]);
  my(den=lcm(denominator(v[1]),lcm(denominator(v[2]),denominator(v[3]))));
  v=apply(x->x*den,v);
  my(H=sum(j=1,#terms,terms[j][1]*v[1]^terms[j][2]*v[2]^terms[j][3]*v[3]^terms[j][4]));
  my(deg=poldegree(H),gc=poldegree(gcd(H,deriv(H))),constant=lift(subst(H,z,0)));
  if(deg!=2040||gc!=0||constant==0,error("unexpected independent branch count"));
  print("column ",column," negative axis ",negative," H degree in z=u^3 ",deg," derivative gcd degree ",gc," H(0) ",constant," geometric simple u-zeros ",3*deg);
))};
quit;
'''.replace('TERMS', '['+','.join('['+','.join(map(str,row))+']' for row in terms)+']')
(here/'quartic_discriminant_audit.gp').write_text(program)
print(json.dumps({'resultant_verified':True,'square_class_degree':8,'monomials':len(terms)}))
