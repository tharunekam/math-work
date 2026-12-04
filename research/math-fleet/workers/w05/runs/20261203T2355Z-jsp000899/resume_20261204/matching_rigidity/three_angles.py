"""Exact polynomial certificate for one symmetric three-leaf pattern."""
from itertools import combinations,combinations_with_replacement
from sympy import Poly,QQ,sqrt,symbols,sympify
x=symbols("x")
K=QQ.algebraic_field(sqrt(3))
P=lambda expr:Poly(expr,x,domain=K)
def red(expr):
    n,d=sympify(expr).as_numer_denom()
    p,q=P(n),P(d)
    g=p.gcd(q)
    p,q=p.exquo(g),q.exquo(g)
    scale=q.LC()
    return p.mul_ground(1/scale),q.monic()
def main():
    W=( (1-3*x*x)/(1+3*x*x),2*x/(1+3*x*x) )
    angles=((1,0),W,(sqrt(3)/2,sqrt(3)/6),((W[0]+3*W[1])/2,(W[0]-W[1])/2),(QQ(1,2),QQ(1,2)))
    expressions=[2*(1-c*d-3*s*t) for (c,s),(d,t) in combinations(angles,2)]
    expressions.extend(3-2*c-2*d+2*(c*d-3*s*t) for (c,s),(d,t) in combinations_with_replacement(angles,2))
    forms=[]
    for f in expressions:
        n,d=red(f)
        if n and (n,d) not in forms:forms.append((n,d))
    assert len(forms)>=9
    def diff(i,j):
        a,b=forms[i]; c,d=forms[j]
        return a*d-c*b
    def cnt_values(mod):
        reps=[]
        for i in range(len(forms)):
            if all(diff(i,j).rem(mod) for j in reps):reps.append(i)
        return len(reps)
    # At most 8 true values forces one of these rational functions to coincide.
    factors={f.monic() for i,j in combinations(range(9),2) for f,_ in diff(i,j).factor_list()[1]}
    print('formal lengths',len(forms),'first-nine irreducible factors',len(factors))
    for f in sorted(factors,key=lambda z:str(z.as_expr())):
        if cnt_values(f)>=9:continue
        # A denominator zero cannot occur over the real angle parameter.
        eps=K.from_sympy(f.eval(0)) if f.degree()==1 else K.zero
        if f.degree()==1:
            root=-eps
            # Compare the exact real radicals in their designated embedding.
            value=K.to_sympy(root)
            assert bool(value<=0) or bool(value>=2/sqrt(3)-1),(f,value)
        else:
            # Rational Sturm after taking the field norm. Its zeros include
            # every real zero of f. All permitted x lie in (0, 1/6).
            expr=f.as_expr()
            norm=Poly((expr*expr.xreplace({sqrt(3):-sqrt(3)})).expand(),x,domain=QQ)
            norm=norm.exquo(norm.gcd(Poly(x**norm.degree(),x)))
            assert norm.count_roots(0,QQ(1,6))==0,(f,norm)
        print('boundary/exterior',f.as_expr(),cnt_values(f))
if __name__=="__main__":main()
