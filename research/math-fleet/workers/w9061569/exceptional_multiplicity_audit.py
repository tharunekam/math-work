"""Exact small graph and arithmetic controls for exceptional-band proof.
Scalar profiles are not realizations of Ramsey witnesses.
"""
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
import math
import networkx as nx
import sympy as S


def power_sums(poly, n=4):
    c = list(map(int, poly.all_coeffs()))
    size = poly.degree()
    assert c[0] == 1
    out = [size]
    for k in range(1,n+1):
        out.append(-sum(c[i]*out[k-i] for i in range(1,min(size,k-1)+1))
                   -(k*c[k] if k<=size else 0))
    return out


def audit():
    stats=Counter()
    x=S.Symbol('x')
    graphs=list(nx.graph_atlas_g())+[nx.cycle_graph(n) for n in range(4,16)]+[nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.heawood_graph(),nx.desargues_graph()]
    # Two triangles joined through three disjoint paths of length three:
    # equitable quotient [[2,1],[1,1]] gives a positive irreducible pair.
    g=nx.Graph();g.add_nodes_from(range(12))
    g.add_edges_from([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)])
    g.add_edges_from((i,6+i) for i in range(6))
    g.add_edges_from((6+i,9+i) for i in range(3))
    graphs.append(g)
    for g in graphs:
        n=len(g)
        if not n: continue
        A=nx.to_numpy_array(g,dtype='int64'); A2=A@A
        if any(A2[i,j]>1 for i in range(n) for j in range(i)): continue
        deg=list(map(int,A.sum(axis=1)));d=min(deg);H=n-1
        stats['actual_c4free_controls']+=1
        if len(set(deg))>1:stats['irregular_controls']+=1
        assert int((A2@A2).trace())==sum(2*v*v-v for v in deg)
        assert 0<=int((A2@A).trace())<=sum(deg)
        stats['graph_moment_checks']+=1
        pol=S.Matrix(A.tolist()).charpoly(x).as_poly(); factors=S.factor_list(pol)[1]
        for f,m in factors:
            if f.degree()!=2: continue
            _,b,c=map(int,f.all_coeffs());T=-b;D=T*T-4*c
            assert D>0 and math.isqrt(D)**2!=D
            W2=power_sums(f)[2];W4=power_sums(f)[4]
            for ref in (d,d+1):
                assert 2*(W4-2*ref*W2+2*ref*ref)==(W2-2*ref)**2+T*T*D
                stats['quadratic_energy_checks']+=1
            if c>0:
                assert D>=5
                stats['same_sign_irreducible_controls']+=1
        if len(set(deg))!=1 or not nx.is_connected(g):continue
        stats['connected_regular_controls']+=1
        groups=defaultdict(lambda:[0]*5)
        for f,m in factors:
            if f.degree()==1 and int(f.all_coeffs()[1])==-d:
                assert m==1; continue
            sums=power_sums(f)
            groups[m]=[a+b for a,b in zip(groups[m],sums)]
        if len(groups)!=2:continue
        (m,(p,t,u,_,_)),(k,(q,v,w,_,_))=groups.items()
        assert m*p+k*q==H and m*t+k*v==-d and m*u+k*w==n*d-d*d
        delta=q*t-p*v; gamma=q*u-p*w
        assert H*(delta*(q*d-w)+gamma*v)==q*d*((d-1)*delta-gamma)
        stats['two_multiplicity_graph_controls']+=1
        if 2*H==2*d*d+d:
            assert q*(3*delta+2*gamma)%(2*d+1)==0
            stats['exceptional_band_graph_controls']+=1
    # Exact polynomial identities, cleared denominators.
    a,e,k,h,d=S.symbols('a e k h d')
    assert S.expand(-(2*a-1)*(a*a-2*a+4)-(a-1)*(-2*a*a+3*a-7)+3)==0
    assert S.factor((d+F(1,2)-1/a)*(-1+1/a)+(a*a-d)/a+d-1)==(a-1)*(2*a*a-a+2)/(2*a*a) or S.simplify((d+F(1,2)-1/a)*(-1+1/a)+(a*a-d)/a+d-1-(a-1)*(2*a*a-a+2)/(2*a*a))==0
    assert S.simplify(4*(d-1)*(d+4)/(2*d-1)-(2*d+7-9/(2*d-1)))==0
    D=h*h+h+2;dd=h*h+F(3,2)*h+2;H=dd*dd+dd/2;kk=dd*D/4;mm=(H-3*kk)/2
    W4=S.cancel((H*dd*dd+dd*(dd-1)*(1-dd/2)-mm*((h+1)**4+(h-1)**4))/kk)
    candidate=3*h**4+12*h**3+23*h*h+F(1,2)*(41*h+33)+(41*h+6)/(2*D)
    assert S.simplify(W4-candidate)==0
    d0=a*a-F(3,2)*a+1;H0=d0*d0+d0/2
    assert S.simplify(4*(d0*(d0-1)*(1-d0/2)-(d0/a)*(a**4-d0*d0))/(H0-d0/a)+(2*a-1)*(a*a-2*a+4)/(a-1))==0
    stats['symbolic_identities']=5
    profiles=[]
    for y in range(100001):
        n=(y-2)**2+2
        if n%3==0 and (3-y)%(n//3)==0:profiles.append([y,n//3,(3-y)//(n//3)-1])
        stats['three_root_integer_profiles']+=1
    assert profiles==[[1,1,1],[3,1,-1]]
    table=[]
    for b in (1,3):
        for c in range(-(b+3)//2,0):
            z=F(c,b+3);delta=-4*(z*z+F(3,2)*z+F(3,2)+1/z)
            table.append([b,c,str(delta)])
    assert [r for r in table if '/' not in r[2]]==[[1,-2,'4'],[3,-3,'4']]
    for h0 in range(-10000,10001,2):
        if abs(h0)<100:continue
        D0=h0*h0+h0+2;R=41*h0+6
        assert abs(R)<D0
        w4=3*h0**4+12*h0**3+23*h0*h0+F(41*h0+33,2)+F(R,2*D0)
        assert w4.denominator!=1
        stats['macro_fourth_nonintegrality_checks']+=1
    for a0 in range(5,100001):
        assert F(-(2*a0-1)*(a0*a0-2*a0+4),a0-1).denominator!=1
        stats['unbounded_singleton_remainder_checks']+=1
    for e0 in range(2,100001,2):
        d1=e0*e0+3*e0//2+1;D1=2*e0+1
        assert (8*d1*(2*d1-3)+8)%D1==0 and d1*(2*d1-3)%D1!=0
        stats['singleton_modular_checks']+=1
    return {**dict(stats),'three_root_survivors':profiles,'discriminant_table':table,'limitations':'Overlapping labeled small graph controls; scalar profiles and symbolic identities are not large graph realizations.'}

if __name__=='__main__': print(json.dumps(audit(),indent=2,sort_keys=True))
