import itertools, json
import networkx as nx
import sympy as sp
from fractions import Fraction

def inertia(M):
    M=[list(map(Fraction,row)) for row in M.tolist()]; p=q=z=0
    while M:
        n=len(M)
        i=next((i for i in range(n) if M[i][i]),None)
        if i is None:
            pair=next(((i,j) for i in range(n) for j in range(i+1,n) if M[i][j]),None)
            if pair is None:
                z+=n;break
            i,j=pair
            # congruence replacing basis vector i by e_i+e_j
            for k in range(n): M[k][i]+=M[k][j]
            for k in range(n): M[i][k]+=M[j][k]
        order=[i]+[k for k in range(n) if k!=i]
        M=[[M[k][l] for l in order] for k in order]
        v=M[0][0];p+=v>0;q+=v<0
        M=[[M[k][l]-M[k][0]*M[0][l]/v for l in range(1,n)] for k in range(1,n)]
    return p,q,z

def graphs():
    for G in nx.graph_atlas_g():
        if len(G)>=2 and min(dict(G.degree()).values())>=1 and all(len(set(G[u])&set(G[v]))<=1 for u,v in itertools.combinations(G,2)):
            yield G
    for n in (8,9,10,11,12,15,16,20,25): yield nx.cycle_graph(n)
    yield nx.petersen_graph()
    # orthogonal polarity controls over prime fields
    for q in (2,3,5):
        points=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
        G=nx.Graph();G.add_nodes_from(range(len(points)))
        G.add_edges_from((i,j) for i,j in itertools.combinations(range(len(points)),2) if sum(x*y for x,y in zip(points[i],points[j]))%q==0)
        yield G

def main():
    out=dict(graphs=0,irregular=0,connected_leaves=0,spectral_ledgers=0,negative_inertia=0,nonzero_nullity=0,cubic_checks=0,strict_rank_improvements=0,strict_positive_improvements=0,arithmetic_profiles=0)
    for G in graphs():
        n=len(G); deg=list(dict(G.degree()).values()); d=min(deg); D=max(deg)
        A=sp.Matrix(nx.to_numpy_array(G,dtype=int).tolist()); A2=A*A
        assert all(A2[i,j]<=1 for i,j in itertools.combinations(range(n),2))
        L=sp.ones(n)+sp.diag(*[g-1 for g in deg])-A2
        assert all(L[i,i]==0 for i in range(n))
        ell=[sum(L.row(i)) for i in range(n)]
        out['graphs']+=1;out['irregular']+=d!=D
        out['connected_leaves']+=nx.is_connected(nx.from_numpy_array(__import__('numpy').array(L.tolist(),dtype=int)))
        for t in (1,2,3):
            B=L+t*sp.eye(n);a=D+t-1;S=max(a,max(ell)+t)
            p,q,z=inertia(B);R=p+q
            assert R==sp.polys.matrices.DomainMatrix.from_Matrix(B).rank()
            m1=t*n;m2=int(sp.trace(B*B));m3=int(sp.trace(B*B*B));assert m3>=0
            out['spectral_ledgers']+=1;out['negative_inertia']+=q>0;out['nonzero_nullity']+=z>0
            F=sum(abs(x-t*(D-1)) for x in ell)
            old=Fraction(m1,a)+Fraction(F,S*a)-Fraction(2*(S-a),a)
            oldp=Fraction(m1,a)+Fraction(F-S*(S-a)-(S*S-a*a),a*(a+S))
            strict=False
            for u in [Fraction(1,2),Fraction(1),Fraction(2),Fraction(a,2),Fraction(a),Fraction(2*a),Fraction(4*a)]:
                C=(S-a)*(S+u)**2
                rhs=m3+(2*u-a)*m2+(u*u-2*a*u)*m1-C
                assert a*u*u*R>=rhs
                strict|=bool(rhs/(a*u*u)>old)
                out['cubic_checks']+=1
            out['strict_rank_improvements']+=int(strict)
            P=a*p+(S-a);W=max(0,m2-a*P-S*(S-a));V=P-m1;T=a*a*P+S*(S*S-a*a)
            assert V>=0 and W*W<=V*T
            k=max(0,int(sp.ceiling(oldp)))
            P0=a*k+(S-a);W0=max(0,m2-a*P0-S*(S-a));V0=P0-m1;T0=a*a*P0+S*(S*S-a*a)
            out['strict_positive_improvements']+=int(bool(V0<0 or W0*W0>V0*T0))
    for j in range(1,101):
        b=Fraction(4*j+3,2)
        for t in range(1,2*j+1):
            assert b-t>1
            u=b/(b-t)
            new=t+2*(b-t)/u-b/u**2
            assert new==t+(b-t)**2/b and new>t+(b-t)/b
            assert t+(b-t)**2/(2*b-t)>t+(b-t)/(1+b)
            out['arithmetic_profiles']+=1
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':main()
