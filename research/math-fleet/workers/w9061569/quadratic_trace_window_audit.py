"""Exact quadratic-window and two-reflection audits; uses archived square-factor helpers."""
import json, math
from fractions import Fraction as F
from functools import lru_cache
try:
    from erdos552_square_factor_mass_audit import sp,nx,np,x,frac,powers,nonnegative_with_radical,is_c4_free,projective_plane_incidence,polarity
    from erdos552_square_factor_principal_audit import log_rat_upper,principal_pure_graph
except ModuleNotFoundError:
    from square_factor_mass_audit import sp,nx,np,x,frac,powers,nonnegative_with_radical,is_c4_free,projective_plane_incidence,polarity
    from square_factor_principal_audit import log_rat_upper,principal_pure_graph


@lru_cache(None)
def reflect(f,shift=0):
    return sp.Poly((-1)**f.degree()*f.as_expr().subs(x,-x-shift),x)


@lru_cache(None)
def factors(poly,omit_min):
    fs=[(f,k,[(frac(a),frac(b)) for (a,b),_ in f.intervals(eps=sp.Rational(1,10**12))],powers(f)) for f,k in sp.factor_list(poly)[1]]
    assert all(len(ii)==f.degree() and all(a>=0 or b<=0 for a,b in ii) for f,k,ii,p in fs)
    idx=(min(range(len(fs)),key=lambda i:fs[i][2][0][0]) if omit_min else max(range(len(fs)),key=lambda i:fs[i][2][-1][1]))
    a,b=fs[idx][2][0 if omit_min else -1]
    assert all(i==idx or (b<t[2][0][0] if omit_min else t[2][-1][1]<a) for i,t in enumerate(fs))
    return fs,idx,a,b


def cancel(poly,omit_min):
    fs,idx,_,_=factors(poly,omit_min)
    principal=fs[idx][0]; mult={f:k for f,k,_,_ in fs}
    if principal.degree()>1 and reflect(principal) in mult:
        return None
    if principal.degree()==1: mult[principal]-=1
    red=dict(mult); seen=set()
    for f,k in mult.items():
        if f in seen or not k: continue
        g=reflect(f); seen.update((f,g))
        if g==f: red[f]=0
        elif g in mult:
            t=min(k,mult[g]); red[f]-=t; red[g]-=t
    if principal.degree()==1: red[principal]+=1
    result=sp.Poly(1,x)
    for f,k in red.items(): result*=f**k
    p,q=powers(poly),powers(result)
    assert p[1]==q[1] and p[3]==q[3]
    return result


def check(poly,m,omit_min,out):
    d=m*m; n=poly.degree(); fs,idx,a,b=factors(poly,omit_min)
    sqlo=0 if a<=0<=b else min(a*a,b*b); sqhi=max(a*a,b*b)
    u0,u1=sqlo-d,sqhi-d
    rootEmax=max(u0*u0,u1*u1)
    rootThi=b**3-d*a
    H=M=eps=0; W=F(0); P=1; den=F(1); special=[]
    for i,(f,k,ii,p) in enumerate(fs):
        pos=all(a>=0 for a,b in ii); neg=all(b<=0 for a,b in ii)
        mixed=not(pos or neg); deg=f.degree(); omit=i==idx
        if mixed and deg>=3:
            H+=k*deg-omit; continue
        if mixed:
            assert deg==2
            mult=k-omit; eps+=omit
            trace=-int(f.all_coeffs()[1]); constant=-int(f.all_coeffs()[2]); assert constant>0
            D=-2*(p[3]-d*p[1])-(p[4]-2*d*p[2]+2*d*d)
            if trace==-1:
                kk=constant-d
                assert D==2*d+1-2*kk*(kk-1)
                if D>0:
                    assert d-m+1<=constant<=d+m-1
                    assert D<=2*d+1
                    M+=2*mult; W+=D*mult
                    if mult: special.append((constant,2*mult))
                    out['window_pairs']+=mult
                else: out['nonpositive_trace_minus_one_pairs']+=mult
                assert reflect(f,1)==f
            else:
                assert D<=2
                if trace!=-2: assert D<=0
                out['ordinary_pairs']+=mult
                out['ordinary_positive_pairs']+=mult*(D>0)
            continue
        if deg==1 and (f.eval(m)==0 or f.eval(-m)==0): continue
        mult=k-(omit and deg==1)
        if not mult: continue
        P*=abs(int(f.eval(m if pos else -m)))**mult
        if omit and deg>1:
            sm=m if pos else -m
            assert (a-sm)*(b-sm)>0
            den=min(abs(a-sm),abs(b-sm)); assert den>0
            out['incomplete_one_sign']+=1
    p=powers(poly)
    Elo=p[4]-2*d*p[2]+n*d*d-rootEmax
    Tlo=p[3]-d*p[1]-rootThi
    assert Elo>=0 and P>=1
    L=log_rat_upper(F(P)/den)
    tail=Elo+2*Tlo-4*d*L+n
    assert nonnegative_with_radical(d*(H+M+eps)+tail,7,n*Elo)
    assert nonnegative_with_radical(d*(H+eps)+W+tail,7,n*Elo)
    assert W<=F(2*d+1,2)*M
    out['exact_mass_checks']+=1; out['weighted_checks']+=1
    out['positive_window_checks']+=M>0; out['incomplete_mixed_quadratic']+=eps
    return special


def main():
    keys=('graphs','irregular_graphs','exact_mass_checks','weighted_checks','window_pairs','nonpositive_trace_minus_one_pairs','ordinary_pairs','ordinary_positive_pairs','positive_window_checks','incomplete_one_sign','incomplete_mixed_quadratic','cancellation_checks','strict_cancellations','skipped_cancellations','matrix_multiplicity_checks','synthetic_profiles','window_arithmetic_checks','finite_threshold_checks')
    out=dict.fromkeys(keys,0)
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G) and is_c4_free(G)]
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),projective_plane_incidence(2),projective_plane_incidence(3),polarity(3),polarity(5),principal_pure_graph()]
    for G in graphs:
        out['graphs']+=1; deg=list(dict(G.degree()).values()); out['irregular_graphs']+=len(set(deg))>1
        A=sp.Matrix(nx.to_numpy_array(G,dtype=np.int64)); N=len(G)
        p=sp.Poly(A.charpoly(x).as_expr(),x); q=reflect(p,1)
        for mode,poly in enumerate((p,q)):
            red=cancel(poly,bool(mode)); out['skipped_cancellations']+=red is None
            for m in sorted({1,2,math.isqrt(min(deg))}):
                special=check(poly,m,bool(mode),out)
                for b,mul in special:
                    # Same polynomial in the original adjacency under x -> -x-1.
                    assert N-(A*A+A-b*sp.eye(N)).to_DM().rank()>=mul
                    out['matrix_multiplicity_checks']+=1
                if red is not None:
                    check(red,m,bool(mode),out); out['cancellation_checks']+=1
                    out['strict_cancellations']+=red.degree()<poly.degree()
    for m in range(2,26):
        d=m*m
        f=x*x+x-d; g=x*x-x-d; h=x*x+3*x+2-d
        p=sp.Poly((x-2*d)*f**3*g**2*h*(x*x-2)**2*(x-m)*(x+m),x)
        for mode,poly in enumerate((p,reflect(p,1))):
            check(poly,m,bool(mode),out)
            red=cancel(poly,bool(mode)); assert red is not None
            check(red,m,bool(mode),out); out['synthetic_profiles']+=1
        for k in range(-2*m-2,2*m+3):
            D=2*d+1-2*k*(k-1)
            assert (D>0)==(1-m<=k<=m)
            assert D<=2*d+1
            out['window_arithmetic_checks']+=1
    for m in range(100,1001):
        d=m*m
        for eta in (0,1):
            N=d*d+d//2+eta; K=d+d//2+eta
            E=N*K-K*K; taumax=F(N*d,10)
            D=-2*(taumax-d**3+d*d)-E
            Ep=E+4*taumax-4*d**3+4*N*d-2*d*d-2*d+N-1
            assert D>=F(297,1000)*N*d and D+N-1-2*d>=D
            assert E<=Ep and Ep<=F(19012,10000)*N*d
            assert N*Ep<=F(69,5000)**2*(N*d)**2
            assert N<=F(N*d,10000)
            assert F(297,1000)-7*F(69,5000)-F(1,10000)>F(1,5)
            out['finite_threshold_checks']+=1
    out['passed']=True
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=='__main__': main()
