"""Necessary palettes for a D4 orbit with at least five selected generic points."""
import json
from itertools import combinations
from functools import lru_cache
import sympy as s

t=s.Symbol('t',real=True)
sqrt2=s.sqrt(2)
@lru_cache(None)
def pol(expr):
    return s.Poly(s.expand(expr),t,extension=sqrt2)

@lru_cache(None)
def factors(p):
    return tuple(f.monic() for f,m in p.factor_list()[1])

def branches():
    # Coordinates are (X/D,Y/D) in the fundamental sector x>y>0.
    # A nonregular majority orbit has six distances. At least one of 2,4 is among them.
    for R in (s.Rational(1,2),s.Integer(1),s.Integer(2)):
        r=s.sqrt(R)
        yield 'circle_R='+str(R),r*(1-t*t),2*r*t,1+t*t
    for a in (sqrt2/2,s.Integer(1)):
        yield 'x='+str(a),a,t,1
        yield 'y='+str(a),t,a,1
    for a in (s.Integer(1),sqrt2):
        yield 'x+y='+str(a),a-t,t,1
        yield 'x-y='+str(a),a+t,t,1
    yield 'regular_octagon',t,(sqrt2-1)*t,1

def spectrum(X,Y,D):
    R=X*X+Y*Y
    return [2*D*D,4*D*D]+[R+D*D+j for j in (-2*X*D,2*X*D,-2*Y*D,2*Y*D)]+[2*R,4*R,4*X*X,4*Y*Y,2*(X+Y)**2,2*(X-Y)**2]

def intersect(branch,X,Y,D):
    vals=list(map(pol,spectrum(X,Y,D)));forms=list(dict.fromkeys(vals))
    assert len(forms)>=8
    # On any admissible parameter at least one pair among these eight must coincide.
    poss = {f for p,q in combinations(forms[:8],2) for f in factors((p-q).monic())}
    survivors=[]
    for f in sorted(poss,key=lambda z:str(z.as_expr())):
        if pol(D).rem(f).is_zero:continue
        r=[p.rem(f) for p in vals]
        if len(set(r))>7:continue
        # A component of one of these identically at this parameter rules out genericity.
        if any(pol(z).rem(f).is_zero for z in [X,Y,X-Y,X+Y]):continue
        if any(pol(z).rem(f).is_zero for z in [X+Y-D,X-Y-D,X+Y+D,X-Y+D]):continue
        survivors.append({'phi':str(f.as_expr()),'degree':f.degree(),'palette_size':len(set(r)),
                          'palette_classes':[list(dict.fromkeys(r)).index(a) for a in r]})
    return {'branch':branch,'eight_value_factors':len(poss),'possible_parameters':survivors}
def run():
    return [intersect(*z) for z in branches()]
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
