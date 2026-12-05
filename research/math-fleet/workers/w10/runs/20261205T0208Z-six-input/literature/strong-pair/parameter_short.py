"""Source bidegree-(4,4) curve with exact checks on both displayed plane components."""
import sympy as sp
u,v=sp.symbols('u v')
p=(3*u**4*v**4-8*u**4*v**3+6*u**4*v**2-u**4-8*u**3*v**4+4*u**3*v**3-8*u**3*v**2+12*u**3*v+6*u**2*v**4-8*u**2*v**3+4*u**2*v**2+8*u**2*v+6*u**2+12*u*v**3+8*u*v**2+4*u*v+8*u-v**4+6*v**2+8*v+3)
if __name__=='__main__':
    for a in [0,-1,1,sp.I,-sp.I]:
        print(a,sp.factor(p.subs(u,a),extension=sp.I),sp.factor(sp.diff(p,u).subs(u,a),extension=sp.I))
    print('infty',sp.factor(sp.Poly(p,u).LC()),sp.factor(sp.Poly(p,u).coeff_monomial(u**3)))
