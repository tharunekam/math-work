"""Filter the tangent, square-middle-factor conic case by a finite norm computation."""
from pathlib import Path
import json
import sympy as S
from sympy.polys.rings import ring
from sympy import QQ,ZZ
import conic_bsquare as h
from conic_lines import f,allowed
R,q,k=ring('q,k',QQ);o=R.one;n=R.zero
N1=h.norm(1+h.a,h.beta)
tt=S.factor_list(S.fraction(f(S.discriminant(N1,h.v)))[0])[1]
Texpr=next(p for p,e in tt if S.degree(p,h.q)==4)
T=R.from_expr(Texpr).monic()
def red(x):return x.rem(T)
def mul(a,b):return red(a*b)
def addvec(a,b):
 return [(a[i] if i<len(a) else n)+(b[i] if i<len(b) else n) for i in range(max(len(a),len(b)))]
def conv(a,b):
 z=[n]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
    for j,y in enumerate(b):z[i+j]=red(z[i+j]+mul(x,y))
 return z
def coeffs(expr):
 return [R.from_expr(S.expand(S.Poly(expr,h.v).nth(i))) for i in range(S.degree(expr,h.v)+1)]
def estimate():
 A=coeffs(h.A);B=coeffs(h.B);ds=h.d0
 ca=coeffs(f((h.k+1)*h.c));aa=coeffs(f(h.a*ds));bb=R.from_expr(f(h.beta*ds))
 N=[(k+1)*R.from_expr(ds)];N=addvec(N,conv(ca,aa));W=[bb*b for b in ca]
 a=conv(N,N);b=conv(A,conv(N,W));c=conv(B,conv(W,W))
 ns=addvec(addvec(a,[-t for t in b]),c);n0,n1,n2,n3,n4,n5,a=ns
 C=red(4*mul(a,n4)-mul(n5,n5));aa=mul(a,a);D=red(8*mul(aa,n3)-mul(n5,C));a3=mul(a,aa);a4=mul(aa,aa);a5=mul(a,a4)
 cond=[red(64*mul(a3,n2)-mul(C,C)-4*mul(n5,D)),red(64*mul(a4,n1)-mul(C,D)),red(256*mul(a5,n0)-mul(D,D))]
 ks=h.k;qs=h.q;G=None
 for i,g in enumerate(cond):
    print('residual',i,'terms',len(g),'degree',g.degree(1),flush=True)
    if not g:continue
    roots=S.resultant(Texpr,g.as_expr(),qs);print('resultant-degree',S.degree(roots,ks),flush=True)
    G=roots if G is None else S.gcd(G,roots,ks)
 sol=sorted(t for t in S.ground_roots(G,ks) if allowed(t)) if G is not None else []
 print('common',S.factor(G), 'rational candidates',sol,flush=True)
 return {'G':str(S.factor(G)),'candidates':list(map(str,sol))}
if __name__=='__main__':
 out=estimate();Path(__file__).with_name('conic-tangent-result.json').write_text(json.dumps(out,indent=2)+'\n')
