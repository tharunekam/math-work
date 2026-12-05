import json
import sympy as S
a,b,x,y,u=S.symbols('a b x y u')
c=a+b+a*b*x
X=((b-a)*y*y-b)/(a*b)
W=-a*(1+b*x)+4*x*(a*x+1)*c*(b-a)*u*u
rel=y*y-1-4*a*x*(a*x+1)*u*u
def vanishes(mod):
    return S.rem(S.fraction(S.cancel(mod))[0],rel,y)==0
identities=[c*(b-a)*y*y-b*b*(a*x+1)-a*W,
            (1+a*X)*(1+b*X)*(1+c*X)-(2*(b-a)*y*u/b)**2*x*(a*x+1)*W]
assert all(vanishes(e) for e in identities)
assert S.rem(W+a,x,x)==0 and S.cancel(S.rem(W-(b-a),a*x+1,x))==0
squares={i*i%7 for i in range(7)}
admissible=sorted(t for t in squares if (t+1)%7 in {2*n%7 for n in squares})
target=[(33*t*t+46*t+17)%7 for t in admissible]
assert admissible==[0,1] and not(set(target)&squares)
print(json.dumps(dict(polynomial_identities=2,remainder_identities=2,
    squares_mod_7=sorted(squares),possible_t_mod_7=admissible,
    required_squares_mod_7=target,contradiction=True),indent=2))
