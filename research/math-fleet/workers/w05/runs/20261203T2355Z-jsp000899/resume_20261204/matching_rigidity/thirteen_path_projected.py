"""Bivariate projections after the exact ternary-word pivots."""
from functools import lru_cache
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring
from thirteen_path_three import x,y,z,V,find,trigpoly,model,words

@lru_cache(None)
def context(piv):
    B=[i for i in V if i!=piv];R,U,W=ring(','.join(map(str,B)),sp.ZZ)
    if piv==x:N=W-U;D=1-3*U*W
    else:N=2*W;D=1+3*W**2
    # Scalar factors listed below are nonzero at any physical point.
    # Values promoted from surviving coordinates use the same denominator.
    value=[N if i==piv else D*(U if i==B[0] else W) for i in V]
    must=[D]+value+[value[1]-value[0],value[2]-value[1]]+[3*v*v-D*D for v in value]
    forbidden={g for q in must for g,k in q.factor_list()[1]}
    return R,(U,W),B,N,D,forbidden

@lru_cache(None)
def substituted(piv,p):
    R,(U,W),B,N,D,forbidden=context(piv)
    raw=trigpoly(p);j=V.index(piv);degree=raw.degree(piv);v=R.zero
    for ex,c in raw.terms():
        e=list(ex);a=e.pop(j)
        v+=int(c)*N**a*D**(degree-a)*U**e[0]*W**e[1]
    if not v:return None
    for h in forbidden:
        while v%h==0:v=v.exquo(h)
    c,v=v.primitive()
    v=sp.Poly.from_dict(v.to_dict(),B,domain=sp.ZZ)
    if v.LC()<0:v=-v
    return v

@lru_cache(None)
def resultant(f,g,drop):
    keep=next(i for i in f.gens if i!=drop)
    return sp.Poly(sp.resultant(f.as_expr(),g.as_expr(),drop),keep,domain=sp.QQ)

@lru_cache(None)
def possible(g,v):
    if g.is_zero:return True
    if g.degree()==0:return False
    f=g.sqf_part(); p=sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)
    f=f.exquo(f.gcd(p))
    return f.count_roots(0,sp.Rational(3,20) if v==x else sp.Rational(3,5))>0

def check(piv,eqs):
    C=context(piv);B=C[2]
    rows=[]
    for row in eqs:
        vals={substituted(piv,p) for p in row}
        if None in vals:continue
        vals={f for f in vals if f.total_degree() and not(all(c>0 for c in f.coeffs()) or all(c<0 for c in f.coeffs()))}
        if not vals:return []
        rows.append(vals)
    rows.sort(key=lambda r:(len(r),sum(f.total_degree() for f in r)))
    left=[]
    for F in rows[0]:
      for f,k in F.factor_list()[1]:
        if all(c>0 for c in f.coeffs()) or all(c<0 for c in f.coeffs()):continue
        d=B[1] if f.degree(B[1]) else B[0];v=B[0] if d==B[1] else B[1]
        proj=sp.Poly(0,v,domain=sp.QQ)
        for row in rows[1:]:
            s=sp.Poly(1,v,domain=sp.QQ)
            for g in row:
                if g.rem(f).is_zero:s=sp.Poly(0,v,domain=sp.QQ);break
                s*=resultant(f,g,d)
                if s.is_zero:break
            proj=proj.gcd(s)
            if not possible(proj,v):break
        if possible(proj,v):left.append((f.as_expr(),proj.as_expr()))
    return left

def run():
 stats=Counter()
 for i,(b,*_) in enumerate(words()):
    if len(set(b))!=4 or b>tuple(b[(3-j)%13] for j in range(13)):continue
    freq,eqs,polys=model(b); pivot=find(eqs)
    if pivot is None:
        assert b in [tuple(map(int,'1111102323201')),tuple(map(int,'1111103232301'))]
        stats['two alternating turns']+=1;continue
    _,row,branches=pivot
    if set(branches)=={(x,3*y*z-1,z-y),(x,y*z-1,-y-z)}:piv=x
    else:
        assert set(branches)=={(z,3*y*y+1,-2*y),(z,y*y-1,-2*y)}
        piv=z
    left=check(piv,[r for r in eqs if r!=row])
    print(i,''.join(map(str,b)),'free',piv,'left',left,flush=True)
    stats['projected']+=1;stats['residual']+=len(left)
 print(dict(stats),flush=True)
 assert stats=={'two alternating turns':2,'projected':48,'residual':0}
if __name__=='__main__':run()
