"""Certify seed-line membership for every remaining large-orbit anchor.
A rational isolating interval and a rational irreducible factor select the
real y-coordinate. Quadratic-field zero tests distinguish the two embeddings.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from mpmath import iv
import sympy as sy
from pure_one import SS,DS,t,rt,S,D,qpoints,spectrum,within,distinct_lb,disjoint,kiv,isolate

@lru_cache(None)
def domain(si,ci,typ,ri):
    sx,syy=SS[si];c=DS[ci];k=c-sx*sx-syy*syy
    if ri<4:U,V,W=0,0,DS[ri]
    else:
        px,py=SS[ri-4];U,V,W=2*(sx-px),2*(syy-py),k+px*px+py*py
    if typ=='4R':A,b,d,e=8*sx-U,0,8*syy-V,4*k-W
    else:A,b,d,e=-U,4,-V,-W
    A=sy.expand(A);f=sy.expand(b*t*t+d*t+e)
    h=sy.expand((f+A*sx)**2+A*A*((t-syy)**2-c)) if A!=0 else f
    P=sy.Poly(sy.expand(h*h.xreplace({rt:-rt})),t,domain=sy.QQ).sqf_part().monic()
    return A,f,sx,syy,c,P

@lru_cache(None)
def factor_at(P,j):
    lo,hi=isolate(P.as_expr())[j]
    factors=[q.monic() for q,n in sy.factor_list(P)[1]]
    hits=[f for f in factors if (f.eval(lo)==0 if lo==hi else f.count_roots(lo,hi)==1)]
    assert len(hits)==1,(P,j,hits)
    return hits[0]

def eval_poly(p,y):
    r=iv.mpf(0)
    for c in p.all_coeffs():r=r*y+kiv(c)
    return r

def zero_at(expr,phi,y):
    expr=sy.expand(expr);a=sy.Poly(expr.subs(rt,0),t,domain=sy.QQ);b=sy.Poly(expr.coeff(rt),t,domain=sy.QQ)
    assert sy.expand(a.as_expr()+rt*b.as_expr()-expr)==0
    a=a.rem(phi);b=b.rem(phi)
    if a.is_zero:return b.is_zero
    if b.is_zero:return False
    if not (a*a-3*b*b).rem(phi).is_zero:return False
    # If the norm vanishes, exactly one of a+sqrt3*b and its conjugate
    # vanishes unless a and b both vanish. Their physical signs decide which.
    aa,bb=eval_poly(a,y),eval_poly(b,y)
    assert (aa.a>0 or aa.b<0) and (bb.a>0 or bb.b<0)
    return (aa.a>0)!=(bb.a>0)

def witness_line(key,q):
    si,ci,typ,ri,j,sg=key;A,f,sx,syy,c,P=domain(si,ci,typ,ri);phi=factor_at(P,j);x,y=q
    for h,k in combinations(range(8),2):
        p,v=SS[h],SS[k]
        a,b=sy.expand(v[1]-p[1]),sy.expand(p[0]-v[0]);e=sy.expand(-a*p[0]-b*p[1])
        L=kiv(a)*x+kiv(b)*y+kiv(e)
        if L.a>0 or L.b<0:continue
        if A!=0:
            ok=zero_at(A*(b*t+e)-a*f,phi,y)
        elif a==0:
            ok=zero_at(b*t+e,phi,y)
        else:
            n=-b*t-e-a*sx
            # The point on the proposed line at abscissa parameter y has
            # x=−(b*y+e)/a. Verify its old circle, then select the actual x branch.
            ok=zero_at(n*n+a*a*((t-syy)**2-c),phi,y)
            if ok and not zero_at(n,phi,y):
                ns=-(kiv(b)*y+kiv(e))/kiv(a)-kiv(sx)
                assert ns.a>0 or ns.b<0
                ok=sg==(1 if ns.a>0 else -1)
        if ok:return (h,k),int(phi.degree())
    return None,None

def run():
    counts=Counter();lines=Counter();residual=[];descriptions=[]
    for key,q in qpoints():
        counts['candidate_branches']+=1
        lb=distinct_lb(D+spectrum(q)+within(q))
        if lb>=13:
            counts['thirteen_or_more_separated_squared_lengths']+=1;continue
        line,degree=witness_line(key,q)
        if line is None:residual.append(key);continue
        counts['exact_seed_pair_collinearity']+=1;lines[degree]+=1
        descriptions.append({'branch':list(key),'seed_line':list(line),'rational_minimal_polynomial_degree_y':degree})
    return {'counts':dict(counts),'rejected_y_degrees':dict(lines),'unresolved':residual,'seed_collinearity_certificates':descriptions}
if __name__=='__main__':print(json.dumps(run(),indent=2))
