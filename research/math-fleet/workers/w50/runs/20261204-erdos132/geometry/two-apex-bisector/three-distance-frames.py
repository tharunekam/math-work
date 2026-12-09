"""All non-kite positive-dimensional three-distance configurations of four planar sites.

Use split coordinates with norm XY and clear denominators by uniform similarity.
The first ring generator w is algebraic over the free phase t.
"""
from itertools import combinations
from flint import fmpz_mpoly_ctx,nmod_poly

R=fmpz_mpoly_ctx.get(('w','t','v'))
w,t,v=R.gens()
Z=R.constant(0)
I=R.constant(1)
P0=[(Z,Z),(t,t),(t*t,I)]
MODELS={
    'equilateral-circle': ([(Z,Z),(t,t),(t*w,t*(1-w)),(t*t,I)],w*w-w+1),
    'parallelogram': (P0+[(t-t*t,t-1)],w),
    'trapezoid': (P0+[(t-1,t-t*t)],w),
    'equal-circle-intersection': (P0+[(w,t-w)],w*w-t*w+2*t*t-t**3-t),
    'two-equal-pairs': (P0+[(w,t-w)],w*w-(t*t+t-1)*w+t*t-t),
    'rectangle': ([(Z,Z),(2*I,2*I),(t,-t),(2+t,2-t)],w),
}

def residue(phi,p,phase):
    a,b,c=[int(phi(k,phase,0))%p for k in (0,1,2)]
    two=pow(2,-1,p)
    u=(c-2*b+a)*two%p
    poly=nmod_poly([a,(b-a-u)%p,u],p)
    roots=sorted(int(r) for r,e in poly.roots() if e==1)
    if not roots:raise ArithmeticError('no simple phase residue')
    return roots[0]

def weak_frames(P,phi):
    red=lambda g:g%phi
    pairs=list(combinations(range(4),2))
    rep={}
    for i,j in pairs:
        x,y=P[i];u,s=P[j];e,f=red(x-u),red(y-s)
        rep.setdefault(str(red(e*f)),(e,f))
    assert len(rep)==3
    for i,(x,y) in enumerate(P):
        for l,(e,f) in enumerate(rep.values()):
            yield f'circle-{i}-{l}',[(red(v*A),red(v*B)) for A,B in P]+[(red(v*x+e*v*v),red(v*y+f))]
    for i,j in pairs:
        (x,y),(u,s)=P[i],P[j];a,b,c=red(s-y),red(u-x),red(u*s-x*y)
        yield f'axis-{i}-{j}',[(red(b*A),red(b*B)) for A,B in P]+[(red(b*v),red(c-a*v))]
        yield f'line-{i}-{j}',P+[(red(x+v*(u-x)),red(y+v*(s-y)))]
