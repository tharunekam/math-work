"""Audit the stronger mixed-sign count, with no principal-conjugate exception.
Uses helpers from erdos552_square_factor_mass_audit.py in the same directory.
"""
import json, math
from fractions import Fraction as F
try:
    from erdos552_square_factor_mass_audit import (
        sp, nx, np, x, frac, powers, log_int_upper, nonnegative_with_radical,
        is_c4_free, projective_plane_incidence, polarity,
    )
except ModuleNotFoundError:
    from square_factor_mass_audit import (
        sp, nx, np, x, frac, powers, log_int_upper, nonnegative_with_radical,
        is_c4_free, projective_plane_incidence, polarity,
    )

def log01_lower(q, terms=18):
    assert 1<=q<=2
    y=(q-1)/(q+1)
    return 2*sum((y**(2*i+1)/F(2*i+1) for i in range(terms)),F(0))

def log_int_lower(a):
    k=a.bit_length()-1
    return k*log01_lower(F(2))+log01_lower(F(a,2**k))

def log_rat_upper(q):
    return log_int_upper(q.numerator)-log_int_lower(q.denominator)

def principal_pure_graph():
    G=nx.petersen_graph()
    order=[0,2,4,1,3,5,6,7,8,9]
    for a,b in zip(order,order[1:]+order[:1]):
        assert not G.has_edge(a,b)
        G.add_edge(10+a,10+b)
    G.add_edges_from((i,10+i) for i in range(10))
    assert is_c4_free(G)
    assert set(dict(G.degree()).values())=={3,4}
    return G

def check(poly,m,out):
    n=poly.degree(); d=m*m
    fs=[]
    for f,k in sp.factor_list(poly)[1]:
        ii=[(frac(a),frac(b)) for (a,b),_ in f.intervals(eps=sp.Rational(1,10**12))]
        assert len(ii)==f.degree()
        assert all(a>=0 or b<=0 for a,b in ii)
        fs.append((f,k,ii,powers(f)))
    idx=max(range(len(fs)),key=lambda i:fs[i][2][-1][1]); a,b=fs[idx][2][-1]
    assert a>=0 and all(i==idx or t[2][-1][1]<a for i,t in enumerate(fs))
    u0=a*a-d; u1=b*b-d
    rootEmax=max(u0*u0,u1*u1); rootEmin=0 if u0<=0<=u1 else min(u0*u0,u1*u1)
    rootTlo=a**3-d*b; rootThi=b**3-d*a
    B=0; ng=0; Eg=0; Tg=0; norm=1; den=F(1); incomplete=False
    for i,(f,k,ii,p) in enumerate(fs):
        pos=all(a>=0 for a,b in ii); neg=all(b<=0 for a,b in ii)
        if not(pos or neg):
            B+=k*f.degree()-(i==idx); continue
        if f.degree()==1 and (f.eval(m)==0 or f.eval(-m)==0): continue
        mult=k-(i==idx and f.degree()==1)
        if not mult: continue
        norm*=abs(int(f.eval(m if pos else -m)))**mult
        ng+=mult*f.degree(); Eg+=mult*(p[4]-2*d*p[2]+d*d*p[0]); Tg+=mult*(p[3]-d*p[1])
        if i==idx and f.degree()>1:
            assert pos
            incomplete=True; ng-=1
            den=min(abs(a-m),abs(b-m)); assert den>0 and (a-m)*(b-m)>0
            out['one_sign_irrational_principal']+=1
            out['principal_conjugates_no_longer_counted']+=k*f.degree()-1
    p=powers(poly)
    Eall=p[4]-2*d*p[2]+n*d*d; Tfull=p[3]-d*p[1]
    Elo=Eall-rootEmax; Tlo=Tfull-rootThi; Thi=Tfull-rootTlo
    assert Elo>=0
    Eglo=Eg-rootEmax if incomplete else Eg
    Tgabs=max(abs(Tg-rootThi),abs(Tg-rootTlo)) if incomplete else abs(Tg)
    L=log_rat_upper(F(norm)/den)
    assert nonnegative_with_radical(Eglo-4*d*ng-8*d*L,8,n*Elo)
    assert nonnegative_with_radical(Eglo-2*Tgabs-4*d*L,6,n*Elo)
    assert nonnegative_with_radical(d*B+Elo-2*max(abs(Tlo),abs(Thi))-4*d*L,7,n*Elo)
    out['exact_checks']+=1; out['mixed_root_mass_positive']+=B>0

def main():
    out={k:0 for k in ['graphs','irregular_graphs','exact_checks','one_sign_irrational_principal','principal_conjugates_no_longer_counted','mixed_root_mass_positive','synthetic_controls']}
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G) and is_c4_free(G)]
    special=principal_pure_graph()
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),projective_plane_incidence(2),projective_plane_incidence(3),polarity(3),polarity(5),special]
    for G in graphs:
        deg=list(dict(G.degree()).values()); out['graphs']+=1; out['irregular_graphs']+=len(set(deg))>1
        poly=sp.Poly(sp.Matrix(nx.to_numpy_array(G,dtype=np.int64)).charpoly(x).as_expr(),x)
        if G is special:
            assert any(f.as_expr()==x*x-5*x+5 for f,k in sp.factor_list(poly)[1])
        for m in sorted({1,2,math.isqrt(min(deg))}): check(poly,m,out)
    for m in range(2,26):
        check(sp.Poly(((x-2*m)**2-2)*(x*x+x-m*m)**2*(x+m),x),m,out)
        out['synthetic_controls']+=1
    assert out['one_sign_irrational_principal']>=out['synthetic_controls']+2
    out['passed']=True
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
