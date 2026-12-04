"""Exact forbidden lines and constrained opposite-old orbit search at every finite anchor."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
import json
import sympy as sy
from mpmath import iv
import generic_one as G
from generic_zero import seed,sqdist

def lines():
    zero=(sy.S(0),sy.S(0))
    choices=[('seed',i,j,G.withz[i],G.withz[j]) for i,j in combinations(range(5),2)]
    choices.extend(('axis',i,-1,zero,G.withz[i]) for i in range(5))
    out=[]
    for typ,i,j,p,q in choices:
        a,b=sy.expand(q[1]-p[1]),sy.expand(p[0]-q[0]);c=sy.expand(-a*p[0]-b*p[1]);out.append(((typ,i,j),a,b,c))
    return out
LINES=lines()

@lru_cache(None)
def root_location(ci,oi,rhs,j):
    F=G.equations(ci)[oi][rhs];norm=sy.expand(F*F.xreplace({G.rt:-G.rt}));P=sy.Poly(norm,G.v,domain=sy.QQ).sqf_part().monic()
    lo,hi=G.isol(P.as_expr())[j];s=iv.mpf([G.ivr(lo).a,G.ivr(hi).b]);factors=[p.monic() for p,m in sy.factor_list(P)[1]]
    hits=[p for p in factors if (p.eval(lo)==0 if lo==hi else p.count_roots(lo,hi)==1)];assert len(hits)==1
    return hits[0],s

def zero_at(F,phi,s):
    F=sy.expand(F);a=sy.Poly(F.subs(G.rt,0),G.v,domain=sy.QQ);b=sy.Poly(F.coeff(G.rt),G.v,domain=sy.QQ)
    assert sy.expand(a.as_expr()+G.rt*b.as_expr()-F)==0;a=a.rem(phi);b=b.rem(phi)
    if a.is_zero:return b.is_zero
    if b.is_zero or not (a*a-5*b*b).rem(phi).is_zero:return False
    aa,bb=G.ev(a.as_expr(),s),G.ev(b.as_expr(),s)
    assert (aa.a>0 or aa.b<0) and (bb.a>0 or bb.b<0)
    return (aa.a>0)!=(bb.a>0)

def forbidden(key,q):
    ci=key[1];x,y=q
    if key[0]=='vertical':
        u,w=G.withz[ci+1];p=(u,sy.expand(-w-G.T*(u-1)))
        for name,a,b,c in LINES:
            if sy.expand(a*p[0]+b*p[1]+c)==0:return name
        return None
    assert key[0]=='triangle'
    for name,a,b,c in LINES:
        z=G.ki(a)*x+G.ki(b)*y+G.ki(c)
        if z.a>0 or z.b<0:continue
        phi,s=root_location(*key[1:]);X,Y,d=G.para(ci)
        if zero_at(a*X+b*Y+c*d,phi,s):return name
    return None

def opposite(ci,F):
    # A second orbit with old hit at a different seed is independently
    # normalized; its scalar pinned-length pool is unchanged by symmetry.
    old=G.old[1-ci];stats=Counter();left=[]
    for j in (1,2):
        a,b=seed[0],seed[j];vx,vy=b[0]-a[0],b[1]-a[1];g=sqdist(a,b)
        for h,n in enumerate(F):
            X=g+old-n;U=4*g*old-X*X
            if U.b<0:continue
            rad=iv.sqrt(U) if U.a>=0 else iv.sqrt(iv.mpf([0,U.b]))
            for sign in (-1,1):
                p=(a[0]+(X*vx-sign*rad*vy)/(2*g),a[1]+(X*vy+sign*rad*vx)/(2*g));P=[sqdist(p,a) for a in seed]
                matches=sum(any(not G.disjoint(v,w) for w in P) for v in F)
                stats['possible_signed_intersections']+=1
                if matches>=3:left.append((j,h,sign,matches))
                else:stats['fewer_than_three_pool_matches']+=1
    return stats,left

def run():
    count=Counter();op=Counter();lines=[];active=[];unresolved=[]
    for key,q in G.points():
        if key[0]=='shared_old':continue # same_old.py has excluded this case independently.
        count['finite_anchor_branches']+=1
        if not G.qualifying(q):count['triples_exceed_seven']+=1;continue
        L=forbidden(key,q)
        if L is not None:
            count['exact_forbidden_line']+=1;lines.append({'key':key,'line':L});continue
        C=G.pin(q);F=C[1:];assert G.gap(G.old+F)==6,(key,F)
        assert not G.disjoint(C[0],G.old[key[1]])
        count['admissible_anchor_descriptions']+=1
        stat,candidates=opposite(key[1],F);op.update(stat)
        O=G.orbit(q);n=G.gap(G.old+C+[G.distance(O[0],w) for w in O[1:]])
        active.append({'key':key,'known_orbit_and_seed_length_lower_bound':n,'possible_opposite_orbits':candidates})
        if candidates or n<=7:unresolved.append(key)
    return {'counts':dict(count),'opposite_old_checks':dict(op),'unresolved':unresolved,'active':active,'forbidden_line_witnesses':lines}
if __name__=='__main__':print(json.dumps(run(),indent=2))
