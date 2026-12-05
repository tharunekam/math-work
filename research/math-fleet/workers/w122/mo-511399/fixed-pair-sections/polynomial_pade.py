"""Enumerate every positive polynomial in c of degree at most 16 on the tested residual twists."""
from itertools import combinations
from fractions import Fraction as Q
from math import isqrt
from sympy import Matrix, Poly, Symbol, factor_list
from product_twist_descent import candidates
import json,sys

c=Symbol("c")
def polynomial(roots):
    p=Poly(1,c,domain="QQ")
    for r in roots:p*=Poly(c-r,c,domain="QQ")
    return p

def reverse_coeffs(p):
    return [Q(v) for v in p.all_coeffs()]

def series_quotient(f,g,n):
    s=[Q(1)]
    for i in range(1,n):
        p=f[i] if i<len(f)else Q(0)
        for j in range(1,min(i,len(g)-1)+1):
            p-=g[j]*sum(s[k]*s[i-j-k]for k in range(i-j+1))
        p-=sum(s[k]*s[i-k]for k in range(1,i))
        s.append(p/2)
    return s

def p_from_desc(L):
    return Poly.from_list(L,c,domain="QQ")

def candidate(m,F,G):
    fa,fb=F.degree(),G.degree()
    if max(fa,fb)>m:return None
    da,db=(m-fa)//2,(m-fb)//2
    h=series_quotient(reverse_coeffs(F),reverse_coeffs(G),m)
    if da:
        mat=Matrix([[h[i-j] if i>=j else 0 for j in range(1,da+1)]
                    for i in range(db+1,m)])
        rhs=Matrix([-h[i]for i in range(db+1,m)])
        try:
            sol,free=mat.gauss_jordan_solve(rhs)
        except ValueError:return None
        sol=sol.subs({x:0 for x in free})
        A=[Q(1)]+[Q(v) for v in sol]
    else:
        A=[Q(1)]
    B=[sum(A[j]*h[i-j] for j in range(min(da,i)+1))for i in range(db+1)]
    # All solutions to the truncated system have the same reduced quotient: the
    # cross product vanishes to order m and has degree <= da+db<m. A true
    # constant difference forces coprime factors, so reduce a nonunique choice.
    AR=p_from_desc(A);BR=p_from_desc(B)
    common=AR.gcd(BR);AR=AR.exquo(common);BR=BR.exquo(common)
    if AR.degree()!=da or BR.degree()!=db:return None
    P=F*AR**2;Qp=G*BR**2
    diff=P-Qp
    if diff.degree()!=0:return None
    return P,Q(diff.nth(0))

def solve(a,b,u,v,du,dv):
    supports=[(Q(a),-Q(1,u),-Q(1,v)),(Q(b),-Q(1,u),-Q(1,v))]
    g=Poly(du*dv*(1+u*c)*(1+v*c),c,domain="QQ")
    stats={};accepted=[]
    for m in range(1,17,2):
        xs=set();accepted_here=[]
        for fa in (1,3):
            for fb in (1,3):
                for rs in combinations(supports[0],fa):
                    for ss in combinations(supports[1],fb):
                        if set(rs)&set(ss):continue
                        z=candidate(m,polynomial(rs),polynomial(ss))
                        if z is None:continue
                        P,k=z; lead=(Q(1,a)-Q(1,b))/k
                        if lead<=0:continue
                        x=P.mul_ground(lead)-Poly(Q(1,a),c)
                        key=tuple(map(str,x.all_coeffs()))
                        if key in xs:continue
                        xs.add(key)
                        f=(1+a*x)*(1+b*x)*(1+Poly(c,c)*x)
                        q,r=f.div(g)
                        if not r.is_zero:continue
                        unit,factors=factor_list(q.as_expr());unit=Q(unit)
                        if unit>0 and isqrt(unit.numerator)**2==unit.numerator and isqrt(unit.denominator)**2==unit.denominator and all(e%2==0 for _,e in factors):
                            accepted_here.append(key)
        stats[m]=len(xs)
        accepted.extend(accepted_here)
    return dict(tested=stats,sections=accepted)

if __name__=="__main__":
    rows=list(candidates(sys.argv[1]))
    for i in map(int,sys.argv[2:]):
        print(json.dumps([i,solve(*rows[i])],separators=(',',':')),flush=True)
