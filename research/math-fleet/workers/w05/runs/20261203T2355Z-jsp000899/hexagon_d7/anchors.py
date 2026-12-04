"""Exact old-circle intersections and all generic pin spectra near a regular hexagon."""
from itertools import combinations
import json
import sympy as sy

s3=sy.sqrt(3);H=sy.Rational(1,2)
S=((1,0),(H,s3/2),(-H,s3/2),(-1,0),(-H,-s3/2),(H,-s3/2));S=tuple(tuple(sy.sympify(t) for t in p) for p in S)
A=(1,3,4);reduce=sy.expand
sub=lambda p,q:(p[0]-q[0],p[1]-q[1]);sq=lambda p:reduce(p[0]*p[0]+p[1]*p[1]);dist=lambda p,q:sq(sub(p,q));det=lambda p,q:reduce(p[0]*q[1]-p[1]*q[0]);m=lambda a,b:(reduce(a[0]*b[0]-a[1]*b[1]),reduce(a[0]*b[1]+a[1]*b[0]))

def radkey(value):
    """Coordinates in the Q-linearly independent squarefree radical basis."""
    coefficients={}
    for monomial,coeff in reduce(sy.sympify(value)).as_coefficients_dict().items():
        assert coeff.is_Rational
        if coeff==0:continue
        if monomial==1:k=1
        else:
            assert monomial.is_Pow and monomial.exp==sy.Rational(1,2) and monomial.base.is_Integer
            k=int(monomial.base);assert k>1 and all(v==1 for v in sy.factorint(k).values())
        assert k not in coefficients;coefficients[k]=coeff
    return tuple(sorted(coefficients.items()))

def orbit(p):return set(m(w,a) for a in (p,(p[0],-p[1])) for w in S)

def run():
    rows=[];orbits={}
    for c,d in combinations(A,2):
        for j in (1,2,3):
            u=sub(S[j],S[0]);g=sq(u);X=g+c-d;W=4*g*c-X*X
            if W<0:rows.append({'old':[c,d],'j':j,'discriminant':int(W),'nonphysical':True});continue
            for sign in ((0,) if W==0 else (-1,1)):
                p=(reduce(1+(X*u[0]-sign*sy.sqrt(W)*u[1])/(2*g)),reduce((X*u[1]+sign*sy.sqrt(W)*u[0])/(2*g)));assert dist(p,S[0])==c and dist(p,S[j])==d
                lines=[(i,k) for i,k in combinations(range(6),2) if det(sub(p,S[i]),sub(S[k],S[i]))==0]
                spec=frozenset(dist(p,w) for w in S);rec={'old':[c,d],'j':j,'sign':sign,'discriminant':int(W),'coords':list(map(str,p)),'seed_lines':lines,'number_pinned':len(spec)}
                assert len({radkey(x) for x in spec})==len(spec)
                if not lines and len(spec)==6:
                    o=frozenset(orbit(p));orbits[o]=spec;rec['generic_admissible']=True
                rows.append(rec)
    distinct=[]
    for o,sp in orbits.items():
        q=sorted(o,key=str)[0];distinct.append({'q':list(map(str,q)),'orbit_size':len(o),'pinned':sorted(map(str,sp)),'old_hits':len(sp&set(A))})
    return {'branches':rows,'admissible_generic_orbits':distinct},orbits


if __name__=='__main__':print(json.dumps(run()[0],indent=2))
