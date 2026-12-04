from functools import lru_cache
from itertools import product
import sympy as sp
from sympy import Poly,QQ,resultant

X,Y=sp.symbols("x y")
pi3=(sp.Rational(1,2),sp.Rational(1,2)) # cos(t), sin(t)/sqrt(3) for t=60 degrees

def angle(t):
    return ((1-3*t*t)/(1+3*t*t),2*t/(1+3*t*t))
def comp(p):
    c,s=p
    return ((c+3*s)/2,(c-s)/2)
A=angle(X); B=angle(Y)
ANGLES=(A,B,comp(B),comp(A),pi3)
def chord(p):return 2*(1-p[0])
def cross(p,q):return 3-2*p[0]-2*q[0]+2*(p[0]*q[0]-3*p[1]*q[1])

@lru_cache(None)
def polynomial(i,j,k):
    return sp.Poly(sp.cancel(cross(ANGLES[i],ANGLES[j])-chord(ANGLES[k])).as_numer_denom()[0],X,Y).primitive()[1]

def orbit(rep):
    neg=tuple(3-t for t in reversed(rep))
    return {r[i:]+r[:i] for r in (rep,neg) for i in range(3)}

def checks(rep):
    conds=set()
    for i,o in enumerate(rep):
        oo=3-rep[(i+1)%3]
        L=[j for j in range(4) if j!=o]
        R=[j for j in range(4) if j!=oo]
        for a,b,rank in ((2,2,2),(1,2,3),(2,1,3)):
            l,r=sorted((L[a],R[b]))
            conds.add((l,r,rank))
    return sorted(conds)



@lru_cache(None)
def factors(i,j,k):
    P=polynomial(i,j,k)
    assert not P.is_zero
    return frozenset(f.monic() for f,_ in P.factor_list()[1])

def ypossible(F):
    if not F:return True
    F=F.sqf_part()
    B=Poly(Y*(3*Y**2+6*Y-1),Y,domain=QQ)
    F=F.exquo(F.gcd(B))
    return F.count_roots(0,QQ(1,6))>0

@lru_cache(None)
def proj(f,g):
    if f==g:return Poly(0,Y,domain=QQ)
    return Poly(resultant(f.as_expr(),g.as_expr(),X),Y,domain=QQ)

def inactive(f):
    e=f.as_expr()
    # Exact normalized polynomials vanishing only at forbidden locations,
    # or strictly positive throughout 0 < x < y < 2/sqrt(3)-1 < 1/6.
    if f.degree(X)==0:return not ypossible(Poly(e,Y,domain=QQ))
    if f.degree(Y)==0:
        return not ypossible(Poly(e.subs(X,Y),Y,domain=QQ))
    if f==Poly(X-Y,X,Y,domain=QQ):return True
    # All-positive-coefficient certificate after rational change of variables
    # x = a/(6(1+a)), y = (a+b+ab)/(6(1+a)(1+b)), a,b>0.
    from sympy import together
    sub={X:X/(6*(1+X)),Y:(X+Y+X*Y)/(6*(1+X)*(1+Y))}
    z=Poly(together(e.xreplace(sub)).as_numer_denom()[0],X,Y,domain=QQ)
    return all(v>=0 for v in z.coeffs()) or all(v<=0 for v in z.coeffs())

inactive=lru_cache(None)(inactive)
def main():
    unresolved=[]
    for rep in product(range(4),repeat=3):
        if rep!=min(orbit(rep)):continue
        options=[]
        for i,j,k in checks(rep):
            fs=factors(i,j,k-1)|factors(i,j,k)
            options.append([f for f in fs if not inactive(f)])
        options.sort(key=len)
        ns=0
        for f in options[0]:
            R=Poly(0,Y,domain=QQ)
            for G in options[1:]:
                if f in G:continue
                Q=Poly(1,Y,domain=QQ)
                for g in G: Q*=proj(f,g)
                R=R.gcd(Q)
                if not ypossible(R):break
            if ypossible(R):unresolved.append((rep,f.as_expr(),R.factor_list()));ns+=1
        print(rep,len(options[0]),ns,flush=True)
    assert not unresolved, unresolved
    print("unresolved",unresolved)
if __name__=="__main__":main()
