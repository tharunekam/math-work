import json
from fractions import Fraction as F
import networkx as nx
import numpy as np
import sympy as sp

x=sp.Symbol('x')
out=dict(graphs=0,irreducible_cubic_factors=0,cubic_singleton_graphs=0,shifted_norm_checks=0,strict_centered_variance_checks=0,nearest_band_graphs=0,exact_energy_checks=0,scalar_gap_checks=0,negative_orientation_checks=0,density_quantization_checks=0,controls=[])
for G in nx.graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    A=nx.to_numpy_array(G,dtype=np.int64)
    B=A@A
    if np.max(B-np.diag(np.diag(B)))>1: continue
    out['graphs']+=1
    d=int(np.min(np.diag(B)))
    g=A.sum(axis=1)
    assert int(np.trace(B@B))==int(np.sum(2*g*g-g))
    E=int(np.trace((B-d*np.eye(n,dtype=np.int64))@(B-d*np.eye(n,dtype=np.int64))))
    assert E==int(np.sum(2*g*g-g-2*d*g+d*d))
    out['exact_energy_checks']+=1
    if n in (d*d+d//2,d*d+d//2+1): out['nearest_band_graphs']+=1
    f=sp.Poly(sp.Matrix(A.tolist()).charpoly(x).as_expr(),x)
    factors=sp.factor_list(f)[1]
    singletons=[p for p,k in factors if p.degree()==1]
    cubics=[(p,k) for p,k in factors if p.degree()==3]
    if singletons and cubics:
        out['cubic_singleton_graphs']+=1
        if len(out['controls'])<4: out['controls'].append({'order':n,'edges':G.number_of_edges(),'graph6':nx.to_graph6_bytes(G,header=False).decode().strip(),'polynomial':str(f.as_expr())})
    for p,k in cubics:
        out['irreducible_cubic_factors']+=1
        _,a,b,c=map(int,p.all_coeffs())
        t=-a
        variance=F(t*t-2*b)-F(t*t,3)
        j=(t+1)//3
        shifted=sp.Poly(p.as_expr().subs(x,x+j),x)
        _,aa,bb,cc=map(int,shifted.all_coeffs())
        assert abs(aa)<=1 and cc!=0
        ss=aa*aa-2*bb
        assert ss>=3 and F(ss)-F(aa*aa,3)==variance
        assert variance>=F(8,3)
        out['shifted_norm_checks']+=1
        out['strict_centered_variance_checks']+=variance>F(9,4)

# Exact rational limit-model checks, not graph realizations.
for a in range(-256,257):
    u=F(a,128)
    if (u+F(1,2))**2 < F(15,32)**2: continue
    v=-1-u
    for j in range(-128,129):
        w=F(j,128)
        z=-1-w
        E=u*u+v*v+w*w+z*z
        alpha=(F(3,2)-E)/2
        if not 0<=alpha<=F(1,2): continue
        gap=u*u+v*v-w*w-z*z
        assert gap>F(3,8) and 8*F(3,8)**2>1
        assert -gap<0
        out['scalar_gap_checks']+=1
        out['negative_orientation_checks']+=1
for C in range(-1000,1001):
    rho=1+F(C,2)
    if 0<=rho<=1:
        assert rho in (0,F(1,2),1)
        out['density_quantization_checks']+=1
assert out['irreducible_cubic_factors'] and out['cubic_singleton_graphs'] and out['scalar_gap_checks']
print(json.dumps(out,sort_keys=True,indent=2))
