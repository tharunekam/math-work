"""Exact reflection-factor cancellation controls for the square-factor mass theorem."""
import json, math
try:
    from erdos552_square_factor_mass_audit import sp,nx,np,x,frac,powers,is_c4_free,projective_plane_incidence,polarity
    from erdos552_square_factor_principal_audit import check,principal_pure_graph
except ModuleNotFoundError:
    from square_factor_mass_audit import sp,nx,np,x,frac,powers,is_c4_free,projective_plane_incidence,polarity
    from square_factor_principal_audit import check,principal_pure_graph

def reflect(f): return sp.Poly((-1)**f.degree()*f.as_expr().subs(x,-x),x)

def reduce_poly(poly):
    fs={f:k for f,k in sp.factor_list(poly)[1]}
    roots={f:[(frac(a),frac(b)) for (a,b),_ in f.intervals(eps=sp.Rational(1,10**12))] for f in fs}
    principal=max(fs,key=lambda f:roots[f][-1][1]); a,b=roots[principal][-1]
    if principal.degree()>1 and reflect(principal) in fs:
        # Principal-factor cancellation is incomplete outside the near-square setting.
        return None
    if principal.degree()==1: fs[principal]-=1
    remaining=dict(fs); seen=set(); cancelled_mixed=0
    for f,k in fs.items():
        if f in seen or not k: continue
        g=reflect(f); seen.update((f,g)); assert reflect(g)==f
        mixed=any(a>0 for a,b in roots[f]) and any(b<0 for a,b in roots[f])
        if g==f:
            remaining[f]=0
            if mixed: cancelled_mixed+=k*f.degree()
        elif g in fs:
            t=min(k,fs[g]); remaining[f]-=t; remaining[g]-=t
            if mixed: cancelled_mixed+=2*t*f.degree()
    if principal.degree()==1: remaining[principal]+=1
    result=sp.Poly(1,x)
    for f,k in remaining.items(): result*=f**k
    p,q=powers(poly),powers(result)
    assert p[1]==q[1] and p[3]==q[3]
    return result,cancelled_mixed

def main():
    out={k:0 for k in ('graphs','irregular_graphs','skipped_principal_reflection','reduced_checks','strict_cancellation','mixed_cancellation','cancelled_mixed_multiplicity','synthetic_controls')}
    aux={k:0 for k in ('exact_checks','one_sign_irrational_principal','principal_conjugates_no_longer_counted','mixed_root_mass_positive')}
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G) and is_c4_free(G)]
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),projective_plane_incidence(2),projective_plane_incidence(3),polarity(3),polarity(5),principal_pure_graph()]
    for G in graphs:
        out['graphs']+=1; out['irregular_graphs']+=len(set(dict(G.degree()).values()))>1
        poly=sp.Poly(sp.Matrix(nx.to_numpy_array(G,dtype=np.int64)).charpoly(x).as_expr(),x)
        r=reduce_poly(poly)
        if r is None: out['skipped_principal_reflection']+=1; continue
        red,mixed=r; out['strict_cancellation']+=red.degree()<poly.degree(); out['mixed_cancellation']+=mixed>0; out['cancelled_mixed_multiplicity']+=mixed
        if red.degree()>1:
            for m in sorted({1,2,math.isqrt(min(dict(G.degree()).values()))}):
                check(red,m,aux); out['reduced_checks']+=1
    for m in range(2,26):
        f=x*x+x-m*m; g=x*x-x-m*m
        poly=sp.Poly((x-2*m*m)*f**3*g**2*(x*x-2)**2*(x-m)*(x+m),x)
        red,mixed=reduce_poly(poly)
        assert red==sp.Poly((x-2*m*m)*f,x)
        assert mixed==12
        check(red,m,aux); out['synthetic_controls']+=1
    out['passed']=True
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
