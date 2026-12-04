"""Exact Gram-ideal screen for five-site four-distance shapes over Q(sqrt(-3)).

Persistent output retains every unresolved positive-dimensional algebraic branch.
"""
from itertools import combinations,product
from fractions import Fraction as F
from functools import lru_cache
from sympy import QQ,Poly,groebner,symbols
from classify_k5_three import edges,perms,canonical_colors,triangles,distance_to,heron,sqr
import sys,json

x,y,z=symbols('x y z')
vs=(x,y,z)
@lru_cache(None)
def poly(f):return Poly(f,x,y,z,domain=QQ)
variables=tuple(map(poly,(1,x,y,z)))
def restricted_words(prefix,k):
    if len(prefix)==10:
        if k==4:yield tuple(prefix)
        return
    for a in range(min(k+1,4)):
        yield from restricted_words(prefix+[a],max(a+1,k))
def reps():
    seen=set()
    for w in restricted_words([0],1):
        if w in seen:continue
        seen.update(canonical_colors([w[i] for i in p]) for p in perms)
        yield w
    assert len(seen)==34105
def matrix(w):
    d=lambda i,j:variables[distance_to(i,j,w)] if i!=j else poly(0)
    return [[d(0,i)+d(0,j)-d(i,j) for j in range(1,5)] for i in range(1,5)]
def minors(w):
    g=matrix(w);out=set();idx=list(combinations(range(4),3))
    for h,rows in enumerate(idx):
        for cols in idx[h:]:
            a,b,c=([g[i][j] for j in cols] for i in rows)
            det=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
            if det:out.add(det.monic())
    return tuple(sorted(out,key=str))
def forbidden(w):
    d=lambda i,j:variables[distance_to(i,j,w)]
    out={variables[i] for i in range(1,4)}|{variables[j]-variables[i] for i,j in combinations(range(4),2)}
    for i,j,k in triangles:
        a,b,c=d(i,j),d(i,k),d(j,k)
        out.add(heron(a,b,c))
    return tuple(p for p in out if p.total_degree()>0)
def rational_points(G):
    # A finite lexicographic basis contains a univariate polynomial in the
    # final variable. Specialize all generators and recurse on the others.
    out=[]
    def go(exprs,variables,tail):
        if not variables:
            if all(not v for v in exprs):out.append(tuple(tail))
            return
        B=groebner(exprs,*variables,domain=QQ,order='lex')
        final=variables[-1]
        eliminator=next((p.as_expr() for p in B.polys if all(p.degree(v)==0 for v in variables[:-1])),None)
        if eliminator is None:raise ValueError('unexpected infinite specialized fiber')
        for t in Poly(eliminator,final,domain=QQ).ground_roots():
            if t<=0 or t==1 or t in tail:continue
            go([p.as_expr().subs(final,t) for p in B.polys],variables[:-1],[t]+tail)
    go([p.as_expr() for p in G.polys],vs,[])
    return out
def realize(w,t):
    values=[F(1)]+list(map(F,t))
    d=lambda i,j:values[distance_to(i,j,w)]
    if any(heron(d(a,b),d(a,c),d(b,c))<=0 for a,b,c in triangles):return []
    offs=[]
    for i in range(2,5):
        a=(1+d(0,i)-d(1,i))/2;b=sqr((d(0,i)-a*a)/3)
        if b is None:return []
        offs.append((a,b))
    for signs in product([1,-1],repeat=2):
        V=[(F(0),F(0)),(F(1),F(0))]+[(a,s*b) for (a,b),s in zip(offs,(1,)+signs)]
        if all((V[i][0]-V[j][0])**2+3*(V[i][1]-V[j][1])**2==d(i,j) for i,j in edges):
            return [[str(a),str(b)] for a,b in V]
    return []
def screen(i,w):
    constraints=minors(w);ban=forbidden(w)
    curves=[];points=set();seen=set();counts={}
    def axis(key):counts[key]=counts.get(key,0)+1
    def visit(polys):
        G=groebner([p.as_expr() for p in polys],*vs,domain=QQ,order='lex')
        gs=tuple(G.polys)
        if gs in seen:return
        seen.add(gs)
        if any(p.total_degree()==0 for p in gs):axis('empty');return
        if any(not G.reduce(p.as_expr())[1] for p in ban):axis('degenerate');return
        if G.is_zero_dimensional:
            axis('finite');points.update(rational_points(G));return
        # Split only when a displayed relation actually has a proper factor.
        # A remaining branch is retained whole, regardless of irreducibility.
        for p in reversed(gs):
            if p.total_degree()==1:continue
            factors=p.factor_list()[1]
            if len(factors)>1 or factors[0][1]>1:
                axis('split')
                for f,_ in factors:visit(gs+(f,))
                return
        axis('nonfinite')
        curves.append([str(p.as_expr()) for p in gs])
    visit(constraints)
    actual=[]
    for t in sorted(points):
        V=realize(w,t)
        if V:actual.append({'parameters':list(map(str,t)),'sites':V})
    return {'class_id':i,'word':w,'branch_counts':counts,'rational_finite_candidates':len(points),'finite_K_realizations':actual,'retained_nonfinite_loci':curves}
if __name__=='__main__':
    lo=int(sys.argv[1]) if len(sys.argv)>1 else 0
    hi=int(sys.argv[2]) if len(sys.argv)>2 else 371
    for i,w in enumerate(reps()):
        if lo<=i<hi:print(json.dumps(screen(i,w),sort_keys=True),flush=True)
