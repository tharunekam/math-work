"""Independent Smith-form check of divided-evaluation degree filtration."""
import json
from collections import Counter
from itertools import combinations
import networkx as nx
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
from erdos552_dyadic_annihilator_audit import powers, ladder, exact_distinct


def audit():
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and
        all(len(set(G[u])&set(G[v]))<=1 for u,v in combinations(G,2))]
    codes=['Iu?gqWcCg','I{c?YGTH_','It?iWpACW','I{PG`CUAo','ItPHOSPDG',
        'J?QIc_qYTH?','QIQ?_LLh@?_Ha?s?@OO_[_@Oa?g','RPg?_@@A[CH?BcCPGPCAQTG?CD@G@G']
    graphs += [nx.from_graph6_bytes(code.encode()) for code in codes]
    graphs += [nx.from_sparse6_bytes(code.encode()) for code in
        [':R__@_bbC`CaD`EdFG_BgHIeFIaCJcE_HMaFMbGOkLNP',
         ':R__@_bbC`CaD`EdFG_BeFIiJaCKgHKL`DKbGaFOkNOP']]
    graphs += [nx.petersen_graph(), nx.cycle_graph(7), nx.complete_bipartite_graph(1,9)]
    counts=Counter(); witness=None; plateau=None
    for G in graphs:
        A=np.array([[int(v) for v in row] for row in nx.to_numpy_array(G,dtype=object)],dtype=object)
        P=powers(A); n=len(A)
        C=sp.Matrix(np.array(P[:n],dtype=object).T.tolist())
        D=smith_normal_form(C,domain=ZZ)
        ds=[abs(int(D[i,i])) for i in range(min(D.rows,D.cols)) if D[i,i]]
        s=exact_distinct(A); assert len(ds)==s
        bs=[len(f)-1 for f in ladder(P,5)]
        expected=[sum(z%(1<<k)!=0 for z in ds) for k in range(1,6)]
        assert expected==bs
        counts['graphs']+=1;counts['filtration_checks']+=5
        counts['odd_prime_rank_checks']+=3
        for p in (3,5,7):
            # Independent modular Gaussian elimination, using exact Python integers.
            X=[[int(C[i,j])%p for j in range(C.cols)] for i in range(C.rows)]
            r=0
            for j in range(C.cols):
                i=next((i for i in range(r,len(X)) if X[i][j]),None)
                if i is None: continue
                X[r],X[i]=X[i],X[r]
                a=pow(X[r][j],-1,p); X[r]=[(a*v)%p for v in X[r]]
                for i in range(r+1,len(X)):
                    a=X[i][j]
                    if a: X[i]=[(u-a*v)%p for u,v in zip(X[i],X[r])]
                r+=1
            assert r==sum(z%p!=0 for z in ds)
        if any(bs[i]==bs[i+1] and bs[i]<s for i in range(4)):
            counts['nonfinal_plateau_graphs']+=1
            if plateau is None:
                plateau=dict(graph6=nx.to_graph6_bytes(G,header=False).decode().strip(),bounds=bs,smith=ds)
        if nx.to_graph6_bytes(G,header=False).decode().strip()=='Iu?gqWcCg':
            assert ds==[1,1,1,1,2,4,4]
            # A seven-row minor with determinant -32, no hidden rational rank test.
            indices=[1,3,53,34,15,40,46]
            M=C[indices,list(range(7))]
            assert M.det()==-32
            E=smith_normal_form(M,domain=ZZ)
            assert [abs(int(E[i,i])) for i in range(7)]==ds
            witness=dict(smith=ds,minor_rows=indices,minor_det=-32,minor=M.tolist())
            witness['minor']=[[int(v) for v in row] for row in witness['minor']]
    assert witness and plateau
    return dict(counts=dict(counts),witness=witness,plateau=plateau,passed=True)


if __name__=='__main__':
    print(json.dumps(audit(),sort_keys=True,indent=2))
