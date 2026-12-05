"""Classify the homothetic patterns {0,1,4,b} in logarithms of affine cubic-field lines."""
import itertools
import json
import sympy as sp

T, X = sp.symbols('T X')
CUBIC_MAP = X**3 + X**2 + X

def polynomial(coefficients, variable, modulus):
    return sp.Poly.from_list(coefficients, variable, modulus=modulus)

def surviving_factor(h, p, b):
    field_polynomial = sp.Poly(h.as_expr().subs(T, CUBIC_MAP), X, modulus=p)
    irreducible = field_polynomial.is_irreducible
    distinct = irreducible and all(
        not sp.Poly(X**j-X**i, X, modulus=p).rem(field_polynomial).is_zero
        for i, j in itertools.combinations((0,1,4,b), 2)
    )
    return bool(distinct)

def coefficients(f):
    return list(map(int, f.all_coeffs()))

def free_witness(p,b):
    for degree in range(1,6):
        for tail in itertools.product(range(p), repeat=degree):
            h = polynomial([1,*tail], T, p)
            if h.is_irreducible and surviving_factor(h,p,b):
                return coefficients(h)
    raise RuntimeError(('no free witness in bounded enumeration',p,b))

def classify(b_value, linear, quadratic):
    # T=0 and T=-1 make X^3+X^2+X-T reducible, in every field.
    B, C = sp.Poly(linear,T,domain=sp.ZZ), sp.Poly(quadratic,T,domain=sp.ZZ)
    for factor in (sp.Poly(T,T,domain=sp.ZZ),sp.Poly(T+1,T,domain=sp.ZZ)):
        while B.rem(factor).is_zero and C.rem(factor).is_zero:
            B, C = B.exquo(factor), C.exquo(factor)
    resultant = abs(int(B.resultant(C)))
    if not resultant:
        raise RuntimeError(('nontrivial common characteristic-zero factor',b_value))
    candidates = [int(p) for p in sp.factorint(resultant)]
    accepted = {}
    for p in candidates:
        g = B.set_modulus(p).gcd(C.set_modulus(p))
        if g.is_zero:
            accepted[p] = [free_witness(p,b_value)]
        else:
            witnesses = [coefficients(h) for h,_ in g.factor_list()[1] if surviving_factor(h,p,b_value)]
            if witnesses:
                accepted[p] = witnesses
    return {'b':b_value,'candidate_primes':candidates,'realizable':accepted}

def main():
    a=b=c=0
    u,v,w=1,0,0
    rows=[]
    for k in range(1,40):
        a,b,c=map(sp.expand,(a+u,b+v,c+w))
        u,v,w=map(sp.expand,(w*T,u-w,v-w))
        if k>=13:
            rows.append(classify(k,b,c))
    print(json.dumps({'sympy':sp.__version__, 'command':'python classify_four_point_clouds.py', 'rows':rows},indent=2))

if __name__=='__main__':
    main()
