"""Exact arithmetic controls for square-degree pure-sign algebraic factor bounds.
No floating-point eigenvalues are used. Principal roots are rationally isolated.
Run: python erdos552_square_factor_mass_audit.py
"""
import json, math
from fractions import Fraction as F
import networkx as nx
import sympy as sp
import numpy as np

x=sp.Symbol('x')

def is_c4_free(G):
    for v in G:
        seen=set()
        for u in G[v]:
            for w in G[u]:
                if w==v: continue
                if w in seen: return False
                seen.add(w)
    return True

def frac(a):
    return F(int(sp.numer(a)),int(sp.denom(a)))

def log01_upper(q, terms=18):
    assert 1<=q<=2
    y=(q-1)/(q+1)
    return 2*sum((y**(2*i+1)/F(2*i+1) for i in range(terms)),F(0))+2*y**(2*terms+1)/(F(2*terms+1)*(1-y*y))

def log_int_upper(a):
    assert a>=1
    k=a.bit_length()-1
    return k*log01_upper(F(2))+log01_upper(F(a,2**k))

def powers(poly):
    # Newton sums for a monic polynomial, through degree four.
    c=[int(v) for v in poly.all_coeffs()]
    assert c[0]==1
    n=poly.degree(); p=[n]
    for k in range(1,5):
        v=sum(c[i]*p[k-i] for i in range(1,min(k-1,n)+1))
        if k<=n: v+=k*c[k]
        p.append(-v)
    return p

def nonnegative_with_radical(a, k, rad):
    assert rad>=0
    return a>=0 or k*k*rad>=a*a

def projective_plane_incidence(p):
    # Prime p; normalized projective point and line representatives.
    pts=[(1,a,b) for a in range(p) for b in range(p)]+[(0,1,a) for a in range(p)]+[(0,0,1)]
    G=nx.Graph(); N=len(pts); G.add_nodes_from(range(2*N))
    for i,u in enumerate(pts):
        for j,v in enumerate(pts):
            if sum(a*b for a,b in zip(u,v))%p==0: G.add_edge(i,N+j)
    return G

def polarity(p):
    pts=[(1,a,b) for a in range(p) for b in range(p)]+[(0,1,a) for a in range(p)]+[(0,0,1)]
    G=nx.Graph(); G.add_nodes_from(range(len(pts)))
    for i,u in enumerate(pts):
        for j in range(i):
            if sum(a*b for a,b in zip(u,pts[j]))%p==0: G.add_edge(i,j)
    return G

def check_poly(poly, m, out):
    n=poly.degree(); d=m*m
    facs=sp.factor_list(poly)[1]
    info=[]
    for f,k in facs:
        intervals=f.intervals(eps=sp.Rational(1,10**12))
        assert sum(mult for _,mult in intervals)==f.degree()
        intervals=[((frac(a),frac(b)),mult) for (a,b),mult in intervals]
        # The irreducible factor is either x or its roots are isolated away from zero.
        assert all(a>=0 or b<=0 for (a,b),_ in intervals)
        info.append((f,k,intervals,powers(f)))
    idx=max(range(len(info)),key=lambda i:info[i][2][-1][0][1])
    a,b=info[idx][2][-1][0]
    assert a>=0
    assert all(i==idx or all(v[0][1]<a for v in item[2]) for i,item in enumerate(info))
    out['principal_rational']+=info[idx][0].degree()==1
    out['principal_irrational']+=info[idx][0].degree()>1
    B=0; ng=0; Eg=0; Tg=0; Qg=0; norm=1
    for i,(f,k,intervals,p) in enumerate(info):
        pos=all(a>=0 for (a,b),_ in intervals)
        neg=all(b<=0 for (a,b),_ in intervals)
        mixed=not(pos or neg)
        if mixed: out['mixed_factors']+=1
        else: out['one_sign_factors']+=1
        if i==idx and f.degree()>1:
            B+=k*f.degree()-1
            continue
        mult=k-(i==idx)
        if not mult: continue
        if mixed:
            B+=mult*f.degree(); continue
        if f.degree()==1 and (f.eval(m)==0 or f.eval(-m)==0):
            out['exact_square_roots']+=mult; continue
        v=abs(int(f.eval(m if pos else -m)))
        assert v>=1
        norm*=v**mult
        ng+=mult*f.degree()
        Eg+=mult*(p[4]-2*d*p[2]+d*d*p[0])
        Tg+=mult*(p[3]-d*p[1]); Qg+=mult*p[2]
    p=powers(poly)
    Eall=p[4]-2*d*p[2]+n*d*d
    u0=a*a-d; u1=b*b-d
    Elo=Eall-max(u0*u0,u1*u1)
    Ehi=Eall-(0 if u0<=0<=u1 else min(u0*u0,u1*u1))
    Tlo=p[3]-d*p[1]-b**3+d*a; Thi=p[3]-d*p[1]-a**3+d*b
    assert Elo>=0
    L=log_int_upper(norm)
    # Norm lower bound and final inequality, with exact conservative principal enclosures.
    assert nonnegative_with_radical(F(Eg)-4*d*ng-8*d*L,8,n*Elo)
    assert nonnegative_with_radical(F(Eg)-2*abs(Tg)-4*d*L,6,n*Elo)
    assert nonnegative_with_radical(d*B+Elo-2*max(abs(Tlo),abs(Thi))-4*d*L,7,n*Elo), (m,n,B,Elo,Tlo,Thi,Eg,Tg,Qg,norm,poly)
    out['mass_checks']+=1
    out['nontrivial_norms']+=norm>1
    out['positive_weighted_mass_certificates']+=d*B>0 and nonnegative_with_radical(d*B+Elo-2*max(abs(Tlo),abs(Thi))-4*d*L,7,n*Elo) and not nonnegative_with_radical(Ehi-2*min(abs(Tlo),abs(Thi)),7,n*Ehi)
    out['strict_nonprincipal_mixed']+=B>0
    out['max_norm_bits']=max(out['max_norm_bits'],norm.bit_length())

def main():
    out={k:0 for k in ('graphs','irregular_graphs','principal_rational','principal_irrational','mixed_factors','one_sign_factors','exact_square_roots','mass_checks','nontrivial_norms','positive_weighted_mass_certificates','strict_nonprincipal_mixed','max_norm_bits','finite_threshold_checks','synthetic_sharp_profiles')}
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G) and is_c4_free(G)]
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),projective_plane_incidence(2),projective_plane_incidence(3),polarity(3),polarity(5)]
    for G in graphs:
        assert is_c4_free(G)
        degs=[v for _,v in G.degree()]; md=min(degs)
        out['graphs']+=1; out['irregular_graphs']+=len(set(degs))>1
        mat=sp.Matrix(nx.to_numpy_array(G,dtype=np.int64))
        poly=sp.Poly(mat.charpoly(x).as_expr(),x)
        for m in sorted({1,math.isqrt(md),2}):
            check_poly(poly,m,out)
    # Exact synthetic eigenvalue profiles of the limiting extremal proportions.
    # A quadratic x^2+x-m^2 contributes mixed-sign roots; x=m-1,-m-1 and +/-m are pure.
    for m in range(2,26):
        p=sp.Poly((x*x+x-m*m)**4*(x-(m-1))*(x+(m+1))*(x-m)*(x+m)*(x-2*m*m),x)
        check_poly(p,m,out); out['synthetic_sharp_profiles']+=1
    # Exact arithmetic supporting the finite m>=100 and rho<=1/10 theorem.
    for m in range(100,1001):
        d=m*m
        for eta in (0,1):
            N=d*d+d//2+eta
            Emax=N*(d+d//2+eta)-(d+d//2+eta)**2
            Tmax=F(N*d,10)-d**3+d*d
            assert Emax<=F(1501,1000)*N*d
            assert Tmax<=-F(899,1000)*N*d
            assert N*Emax<=F(N*d,80)**2
            assert -F(1501,1000)+2*F(899,1000)-F(7,80)>F(1,5)
            out['finite_threshold_checks']+=1
    out['passed']=True
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__': main()
