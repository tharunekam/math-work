"""Exact cycle-count ledgers for C4-free graphs; no numerical spectra.
The graph list overlaps the binary Krylov and mod-four lift audits.
"""
import json
from itertools import combinations, product
from collections import Counter
import networkx as nx
import numpy as np
from erdos552_binary_krylov_audit import polarity
from erdos552_mod4_walk_lift_audit import in_span, SIX


def count_cycles(G,length):
    # Each simple unoriented cycle is visited once: least vertex first,
    # then the lexicographically smaller of its two directions.
    n=len(G);nb=[set(G[v]) for v in range(n)];count=np.zeros(n,dtype=np.int64)
    for root in range(n):
        def visit(path):
            if len(path)==length:
                if root in nb[path[-1]] and path[1]<path[-1]:
                    for v in path:count[v]+=1
                return
            for w in nb[path[-1]]:
                if w>root and w not in path:visit(path+[w])
        visit([root])
    return count


def audit():
    graphs=[g for g in nx.graph_atlas_g() if len(g)>=2 and
            all(len(set(g[u])&set(g[v]))<=1 for u,v in combinations(g,2))]
    for code in ['J?QIc_qYTH?', 'QIQ?_LLh@?_Ha?s?@OO_[_@Oa?g', 'RPg?_@@A[CH?BcCPGPCAQTG?CD@G@G']:
        graphs.append(nx.from_graph6_bytes(code.encode()))
    for code in [':R__@_bbC`CaD`EdFG_BgHIeFIaCJcE_HMaFMbGOkLNP',
                 ':R__@_bbC`CaD`EdFG_BeFIiJaCKgHKL`DKbGaFOkNOP']:
        graphs.append(nx.from_sparse6_bytes(code.encode()))
    for q in (2,3,5,7):
        G=polarity(q);graphs.append(G)
        H=G.copy();H.remove_edge(*sorted(H.edges())[0]);graphs.append(H)
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.cycle_graph(7),nx.windmill_graph(6,3)]
    # Three independently generated cubic C4-free controls; the last is triangle-free.
    # A 4-regular nearest-band control obtained by deleting a matching of high vertices
    # from the already attributed Afzaly-McKay catalogue graph.
    codes=['K?X@aISiCAAP','MCMaG`GWC?_K?P?a_','OIOCGOQGS?C`?ICCP?GIC',
           'Rk?YPH?@K_?F?qI@@OC?`GOGO_G?Eg']
    graphs += [nx.from_graph6_bytes(x.encode()) for x in codes]
    C=Counter();regular_controls=[]
    for G in graphs:
        G=nx.convert_node_labels_to_integers(G);n=len(G);A=nx.to_numpy_array(G,dtype=np.int64,nodelist=range(n))
        dvec=A.sum(1);d=int(min(dvec));D=int(max(dvec));P=A@A;V=P@A
        assert all(P[i,j]<=1 for i in range(n) for j in range(n) if i!=j)
        T=np.diag(V)//2;tri=A*P;c5=count_cycles(G,5);c6=count_cycles(G,6)
        # Independent counts of all unordered pairs of length-three walks.
        row_pairs=(V*(V-1)//2).sum(1)
        neighbor_pairs=np.array([sum(int(dvec[i]+dvec[j]-1)*int(dvec[i]+dvec[j]-2)//2
             for j in np.flatnonzero(A[i])) for i in range(n)],dtype=np.int64)
        shared=tri@(T-1)
        assert np.array_equal(row_pairs,T*(2*T-1)+neighbor_pairs+c6+2*shared)
        assert np.all(shared>=0)
        # Independent count of edges induced by odd entries of the second-power rows.
        e2=(P%2).sum(1);e3=(V%2).sum(1);t2=np.diag((P%2)@A@(P%2).T)//2
        W=tri@dvec
        assert np.array_equal(t2,c5+A@T+W-5*T+2*T*(dvec%2))
        assert np.all((e3-V.sum(1)+2*(T+c6+neighbor_pairs))%4==0)
        assert np.all((t2-(A@T+T+c5+W))%2==0)
        C['graphs']+=1;C['vertices']+=n;C['walk_pair_ledgers']+=n;C['t2_exact_ledgers']+=n
        C['positive_shared_triangle_pair_rows']+=int(np.count_nonzero(shared))
        C['nonzero_five_cycle_rows']+=int(np.count_nonzero(c5))
        C['nonzero_six_cycle_rows']+=int(np.count_nonzero(c6))
        if D<=d+1:
            u=dvec-d;h=A@u;eta=d%2
            assert np.array_equal(e2,d*(d-1)+eta+(d-2*eta)*u+h)
            assert np.all((neighbor_pairs-(1-u)*h)%2==0)
            assert np.all((e3-(d**3+d*d*u+d*h+A@h-2*(T+c6+(1-u)*h)))%4==0)
            assert np.all((t2-(A@T+T+c5+tri@u))%2==0)
            C['consecutive_degree_graphs']+=1;C['consecutive_degree_rows']+=n
        if d==D:
            C['regular_graphs']+=1
            X=A@T+c5
            # All four possibilities for the coefficients of X^3 and X^5.
            survives=in_span([np.ones(n,dtype=np.int64),T,X],c6)
            direct=any(len(set((e3+2*(a5*t2+a3*T))%4))==1 for a3,a5 in product(range(2),repeat=2))
            assert survives==direct
            C['regular_cycle_span_checks']+=1;C['regular_cycle_span_rejections']+=int(not survives)
            C['triangle_free_regular_rejections']+=int(not survives and not np.any(T))
            if n in (d*d+d//2,d*d+d//2+1):C['regular_nearest_band_checks']+=1
            # Test full binary sextic residues, independent of cycle parity.
            Z=[np.eye(n,dtype=np.int64)]
            for j in range(7):Z.append(Z[-1]@A%4)
            diags=np.array([np.diag(p) for p in Z]);binary=lift=0
            for a0 in SIX:
                a=np.array(a0,dtype=np.int64)
                R=Z[6]+sum((int(a[j])*Z[j] for j in range(6)),np.zeros_like(A))
                if np.any(R%2):continue
                binary+=1
                B0=diags[6]+a@diags[:6];B1=diags[7]+a@diags[1:7]
                assert np.all(B0%2==0) and np.all(B1%2==0)
                lift+=int(in_span(diags[:6:2],B0//2) and in_span(diags[2:8:2],B1//2))
            assert survives or lift==0
            if binary and not survives:C['regular_strict_vs_binary']+=1
            code=nx.to_graph6_bytes(G,header=False).decode().strip()
            if code in codes:
                regular_controls.append(dict(graph6=code,n=n,d=d,triangle_free=not bool(np.any(T)),
                    binary_sextic_residues=binary,diagonal_lift_residues=lift,cycle_span_passes=survives,
                    triangles=T.tolist(),five_cycles=c5.tolist(),six_cycles=c6.tolist()))
    return {'counts':dict(C),'regular_controls':regular_controls,'passed':True}

if __name__=='__main__':print(json.dumps(audit(),sort_keys=True,indent=2))
