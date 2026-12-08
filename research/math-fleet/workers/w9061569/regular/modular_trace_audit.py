"""Exact modular trace-budget audit. Requires sympy, networkx."""
import json, warnings
from collections import Counter
import networkx as nx
import sympy as S
warnings.filterwarnings('ignore', category=Warning)
x=S.Symbol('x')
ROWS={17:[65688,102656,12808,4165,82976,67590,2272,9536,531,24596,297,5250,41089,16458,35856,19200,33316],19:[131296,2578,139522,344,149508,49155,17952,42000,266274,90240,263552,360960,197640,38976,264201,8772,69889,53,4236],23:[664064,786437,537,2162736,5308928,16488,137472,20612,32929,65804,6293512,307200,3670144,4358160,1049872,10243,262690,9408,4723712,50178,1179716,346112,2097474]}
def poly(z,p):return S.Poly(z,x,modulus=p)
def factors(z,p):return S.factor_list(poly(z,p))[1]
def budget(P,D,N,p):
    assert S.isprime(p) and p>2 and D%p
    ff=factors(P,p); traces={0}; report=[]; roots=[]; parity_ok=True
    for f,m in ff:
        if f.degree()==1 and f.eval(0)==0:
            report.append({'factor':'x','multiplicity':m,'trace':0});continue
        fs=factors(f.as_expr().subs(x,x*x),p)
        if len(fs)==1:
            assert fs[0][0].degree()==2*f.degree() and fs[0][1]==1
            parity_ok &= m%2==0
            report.append({'factor':str(f.as_expr()),'multiplicity':m,'type':'nonsquare'});continue
        assert len(fs)==2 and all(g.degree()==f.degree() and z==1 for g,z in fs)
        g=fs[0][0]; t=-int(g.all_coeffs()[1])%p
        principal=f.degree()==1 and f.eval(D*D)==0
        lower=(2 if N%p==0 else 1) if principal else 0
        if principal:t=D%p
        traces={(r+(2*a-m)*t)%p for r in traces for a in range(lower,m+1)}
        report.append({'factor':str(f.as_expr()),'multiplicity':m,'root_trace':t,'lower_plus_multiplicity':lower})
        # Explicit polynomial root when nonprincipal factors are simple and principal multiplicity <=2.
        if principal and m<=2:
            roots.append((f**m,poly(D+(x-D*D)*pow(2*D,-1,p),p)%(f**m)))
        elif m==1:
            ev=poly(sum(c*x**(i[0]//2) for i,c in g.terms() if i[0]%2==0),p)
            od=poly(sum(c*x**(i[0]//2) for i,c in g.terms() if i[0]%2==1),p)
            roots.append((f,(-ev*S.invert(od,f))%f))
    return parity_ok, sorted(traces), report, roots

def matpoly(f,B,p):
    n=B.rows;I=S.eye(n); C=S.zeros(n)
    for c in f.all_coeffs():C=(C*B+int(c)*I).applyfunc(lambda t:t%p)
    return C

def main():
    counts=Counter();out=[]
    for n,rows in ROWS.items():
        D=4;R=S.Matrix(n,n,lambda i,j:(rows[i]>>j)&1)
        assert all(sum(R.row(i))==D and sum(R.col(i))==D for i in range(n))
        B=R*R.T; assert all(B[i,j] in (0,1) for i in range(n) for j in range(i))
        assert all(B[i,i]==D and sum(B.row(i))==D*D for i in range(n))
        L=(D-1)*S.eye(n)+S.ones(n)-B
        assert all(L[i,i]==0 and sum(L.row(i))==n-1-D*(D-1) for i in range(n))
        P=B.charpoly(x).as_expr();parity,traces,report,roots=budget(P,D,n,n)
        assert parity and 0 not in traces
        Pp=poly(P,n); assert sum(f.degree() for f,r in roots)==n
        # Chinese remainder construction gives a symmetric root as a polynomial in B.
        H=poly(0,n)
        for f,r in roots:
            q=Pp.exquo(f);H=(H+r*q*S.invert(q,f))%Pp
        assert (H*H-poly(x,n))%Pp==poly(0,n)
        C=matpoly(H,B,n)
        assert C==C.T and (C*C-B).applyfunc(lambda t:t%n)==S.zeros(n)
        assert all(sum(C.row(i))%n==D for i in range(n))
        assert int(C.trace())%n in traces
        out.append({'order':n,'degree':D,'leave_degree':n-1-D*(D-1),'incidence_det':int(R.det()),'gram_det':int(B.det()),'factors':report,'allowed_traces':traces,'polynomial_root_coefficients_high_to_low':list(map(int,H.all_coeffs())),'root_trace':int(C.trace())%n})
    graphs=list(nx.graph_atlas_g())+[nx.cycle_graph(n) for n in range(5,36) if S.isprime(n)]+[nx.petersen_graph(),nx.heawood_graph(),nx.dodecahedral_graph()]
    for G in graphs:
        N=len(G)
        if N<2:continue
        G=nx.convert_node_labels_to_integers(G);D=G.degree(0)
        if D==0 or any(G.degree(i)!=D for i in G):continue
        masks=[sum(1<<j for j in G[i]) for i in G]
        if any((masks[i]&masks[j]).bit_count()>1 for i in range(N) for j in range(i)):continue
        A=S.Matrix(N,N,lambda i,j:int(G.has_edge(i,j)));B=A*A;P=B.charpoly(x).as_expr()
        counts['actual_graphs']+=1
        for p in sorted(set([3,5,7,11]+list(S.factorint(N)))):
            if p==2 or D%p==0:continue
            ok,ts,_,_=budget(P,D,N,p);assert ok and 0 in ts
            counts['actual_prime_tests']+=1
            if N%p==0:counts['isotropic_principal_tests']+=1
            if p==N:counts['prime_order_tests']+=1
    print(json.dumps({'counts':dict(counts),'candidates':out,'passed':True},indent=2))
if __name__=='__main__':main()
