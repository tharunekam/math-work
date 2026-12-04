from functools import lru_cache
from collections import Counter
from math import comb
import sympy as sp
from sympy.polys.rings import ring
from thirteen_path_model import words,model
x,y,z=V=sp.symbols("x y z");R,*G=ring('x,y,z',sp.ZZ)
@lru_cache(None)
def cs(i,j):
    u=G[i]
    return (sum(((-1)**(k//2)*comb(2*j,k)*u**k for k in range(0,2*j+1,2)),R.zero),
            sum(((-1)**(k//2)*comb(2*j,k)*u**k for k in range(1,2*j+1,2)),R.zero))
@lru_cache(None)
def trigpoly(poly):
    lim=[max(k[i] for k,v in poly) for i in range(3)];out=R.zero
    for k,c in poly:
        a,b=R.one,R.zero
        for i,j in enumerate(k):
            u,v=cs(i,j);a,b=a*u-b*v,a*v+b*u
        for i,j in enumerate(k):a*=(1+G[i]**2)**(lim[i]-j)
        out+=c*a
    return sp.Poly.from_dict(out.to_dict(),V,domain=sp.ZZ)

@lru_cache(None)
def sign(e):
    def one(p):
        return all(c>=0 for c in p.coeffs()) or all(c<=0 for c in p.coeffs())
    if not e:return False
    p=sp.Poly(e,*V)
    if one(p):return True
    if p.total_degree()>8:return False
    return one(sp.Poly(e.subs({y:x+y,z:x+y+z},simultaneous=True),*V))

@lru_cache(None)
def facts(p):
    f=trigpoly(p)
    return tuple(g.as_expr() for g,k in f.factor_list()[1] if not sign(g.as_expr()))

def find(s):
    opts=[]
    for row in s:
        if len(row)>2:break
        if max(sum(k) for P in row for k,c in P)>7:continue
        branches=[]
        for f in sorted({f for P in row for f in facts(P)},key=str):
            for j in V:
                if sp.degree(f,j)!=1:continue
                d,c=sp.Poly(f,j).all_coeffs()
                if sign(d) or sign(c):
                    branches.append((j,d,c));break
            else:break
        else:opts.append((sum(sp.count_ops(a)+sp.count_ops(b) for _,a,b in branches),row,branches))
    return min(opts,key=lambda a:(len(a[2]),a[0],str(a))) if opts else None

def main():
 counts=Counter()
 for i,(b,*_) in enumerate(words()):
    if len(set(b))!=4 or b>tuple(b[(3-j)%13] for j in range(13)):continue
    freq,eqs,polys=model(b)
    q=find(eqs)
    print(i,'no pivot' if q is None else q[2],flush=True);counts['no' if q is None else len(q[2])]+=1
 print(counts,flush=True)
if __name__=='__main__':main()
