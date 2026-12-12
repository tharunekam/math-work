"""Exact joint reflection-partner deficit and packing audit."""
import json, math
from fractions import Fraction as F
try:
    from erdos552_quadratic_trace_window_audit import sp,nx,np,x,powers,reflect,factors,nonnegative_with_radical,is_c4_free,projective_plane_incidence,polarity,principal_pure_graph,log_rat_upper
except ModuleNotFoundError:
    from quadratic_trace_window_audit import sp,nx,np,x,powers,reflect,factors,nonnegative_with_radical,is_c4_free,projective_plane_incidence,polarity,principal_pure_graph,log_rat_upper


def double_star(p,q):
    G=nx.Graph(); G.add_edge(0,1)
    G.add_edges_from((0,i) for i in range(2,p+2))
    G.add_edges_from((1,i) for i in range(p+2,p+q+2))
    return G


def partner_control():
    G=nx.complete_graph(3)
    G.add_edges_from((0,i) for i in range(3,11))
    G.add_edges_from((1,i) for i in range(11,19))
    # f=x^2+x-8 occurs in each of the first two components; g in the second,
    # h=x^2+3x-6 in the third. No four-cycle in any component.
    return nx.disjoint_union_all([G,double_star(8,8),double_star(2,18)])


def ledger(f,d):
    p=powers(f); E=p[4]-2*d*p[2]+p[0]*d*d
    T=p[3]-d*p[1]
    return -2*T-E,E


def check(poly,m,omit_min,out):
    assert m>=2
    d=m*m; n=poly.degree(); fs,idx,a,b=factors(poly,omit_min)
    complete={f:k-(i==idx) for i,(f,k,ii,p) in enumerate(fs)}
    left=dict(complete); C=0; W=F(0); M=0; M0=M1=0
    for f,k in complete.items():
        if f.degree()!=2 or int(f.all_coeffs()[1])!=1: continue
        B=-int(f.all_coeffs()[2]); kk=B-d
        if not(d-m+1<=B<=d+m-1): continue
        Df,Ef=ledger(f,d)
        assert Df==2*d+1-2*kk*(kk-1)>0
        assert Ef==2*d-1+2*(kk+1)**2
        g,h=reflect(f),reflect(f,2)
        assert g!=h and reflect(f,1)==f and reflect(g,1)==h
        cg=min(k,complete.get(g,0)); ch=min(k-cg,complete.get(h,0))
        if cg:
            Dg,Eg=ledger(g,d); assert Df+Dg==-2*Ef<=-(4*d-6)
            left[g]-=cg; out['zero_partner_pairs']+=cg
        if ch:
            Dh,Eh=ledger(h,d); assert Df+Dh==4-2*Ef<=-(4*d-6)
            left[h]-=ch; out['minus_one_partner_pairs']+=ch
        left[f]-=cg+ch; C+=cg+ch
        M+=2*left[f]; W+=Df*left[f]
        M0+=2*max(0,k-complete.get(g,0)); M1+=2*max(0,k-complete.get(h,0))
    assert all(k>=0 for k in left.values())
    assert M<=min(M0,M1) and W<=F(2*d+1,2)*M
    out['strict_joint_vs_both']+=M<min(M0,M1)
    out['positive_partner_checks']+=C>0
    H=eps=0; P=1; den=F(1)
    for i,(f,k,ii,p) in enumerate(fs):
        pos=all(a>=0 for a,b in ii); neg=all(b<=0 for a,b in ii)
        deg=f.degree(); omit=i==idx; incomplete=omit and deg>1
        mult=left[f]
        if not(pos or neg):
            if deg>=3: H+=deg*mult+(deg-1 if incomplete else 0)
            else:
                assert deg==2
                eps+=incomplete
                D,E=ledger(f,d)
                tr=-int(f.all_coeffs()[1]); B=-int(f.all_coeffs()[2])
                if not(tr==-1 and d-m+1<=B<=d+m-1):
                    if tr==-2:
                        assert D==2-2*(B-d+1)**2 and B!=d-1
                    assert D<=0
                    out['nonpositive_ordinary_pairs']+=mult
            continue
        if deg==1 and (f.eval(m)==0 or f.eval(-m)==0): continue
        mult+=incomplete
        if not mult: continue
        P*=abs(int(f.eval(m if pos else -m)))**mult
        if incomplete:
            sm=m if pos else -m; assert (a-sm)*(b-sm)>0
            den=min(abs(a-sm),abs(b-sm)); assert den>0
    sqlo=0 if a<=0<=b else min(a*a,b*b); sqhi=max(a*a,b*b)
    rootEmax=max((sqlo-d)**2,(sqhi-d)**2); rootThi=b**3-d*a
    p=powers(poly); Elo=p[4]-2*d*p[2]+n*d*d-rootEmax; Tlo=p[3]-d*p[1]-rootThi
    assert Elo>=0 and P>=1
    L=log_rat_upper(F(P)/den)
    tail=Elo+2*Tlo-4*d*L-(4*d-6)*C
    assert nonnegative_with_radical(d*(H+eps)+W+tail,7,n*Elo)
    assert nonnegative_with_radical(d*(H+eps+M)+F(M,2)+tail,7,n*Elo)
    assert M+4*C+H+eps<=n-1
    out['weighted_partner_checks']+=1; out['packing_checks']+=1
    return (C,M,W,M0,M1)


def both(poly,m,out):
    a=check(poly,m,False,out); b=check(reflect(poly,1),m,True,out)
    assert a[:3]==b[:3] and a[3:]==b[3:][::-1]
    out['shift_invariance_checks']+=1
    return a


def main():
    out=dict.fromkeys(('graphs','irregular_graphs','weighted_partner_checks','packing_checks','shift_invariance_checks','zero_partner_pairs','minus_one_partner_pairs','strict_joint_vs_both','positive_partner_checks','nonpositive_ordinary_pairs','synthetic_profiles','finite_threshold_checks'),0)
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G) and is_c4_free(G)]
    control=partner_control()
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),projective_plane_incidence(2),projective_plane_incidence(3),polarity(3),polarity(5),principal_pure_graph(),control]
    for G in graphs:
        assert is_c4_free(G); out['graphs']+=1
        deg=list(dict(G.degree()).values()); out['irregular_graphs']+=len(set(deg))>1
        poly=sp.Poly(1,x)
        for S in nx.connected_components(G):
            A=sp.Matrix(nx.to_numpy_array(G.subgraph(S),dtype=np.int64))
            poly*=sp.Poly(A.charpoly(x).as_expr(),x)
        for m in sorted({2,3,max(2,math.isqrt(min(deg)))}):
            C,M,W,M0,M1=both(poly,m,out)
            if G is control and m==3:
                assert (C,M,M0,M1)==(2,0,2,2)
                out['genuine_joint_control']={'order':len(G),'reference_degree':m*m,'partner_pairs':C,'joint_mass':M,'separate_zero_mass':M0,'separate_minus_one_mass':M1}
    for m in range(2,26):
        d=m*m; f=x*x+x-d; g=x*x-x-d; h=x*x+3*x+2-d
        for a,b,c in ((2,1,1),(5,1,2),(1,3,3)):
            poly=sp.Poly((x-2*d)*f**a*g**b*h**c*(x-m)*(x+m),x)
            C,M,W,M0,M1=both(poly,m,out)
            assert C==min(a,b+c) and M==2*max(0,a-b-c)
            out['synthetic_profiles']+=1
    for m in range(100,1001):
        d=m*m
        for eta in (0,1):
            N=d*d+d//2+eta; K=d+d//2+eta
            E=N*K-K*K; D=-2*(F(N*d,10)-d**3+d*d)-E
            assert D>=F(297,1000)*N*d
            assert F(297,1000)-7*F(69,5000)-F(1,20000)>F(1,5)
            out['finite_threshold_checks']+=1
    assert 'genuine_joint_control' in out
    out['passed']=True
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=='__main__': main()
