"""Exact mod-four diagonal lift audit for monic degree-six annihilators.
Graph controls do not assert existence of unbounded Ramsey witnesses.
"""
import json
from collections import Counter
from itertools import combinations, product
import networkx as nx
import numpy as np
from erdos552_binary_krylov_audit import polarity

SIX = list(product(range(2),repeat=6))
def bits(v): return sum(int(x%2)<<i for i,x in enumerate(np.asarray(v).ravel()))
def in_span(columns,target):
    piv={}
    for col in columns:
        v=bits(col)
        while v:
            j=v.bit_length()-1
            if j in piv:v^=piv[j]
            else:piv[j]=v;break
    v=bits(target)
    while v:
        j=v.bit_length()-1
        if j not in piv:return False
        v^=piv[j]
    return True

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
    C=Counter(); controls=[]
    for G in graphs:
        n=len(G);A=nx.to_numpy_array(G,dtype=np.int64);D=A@A;np.fill_diagonal(D,0);assert D.max()<=1
        d=int(min(A.sum(1)));Dmax=int(max(A.sum(1)))
        P=[np.eye(n,dtype=np.int64)]
        for j in range(9):P.append(P[-1]@A%4)
        E=[(p%2).sum(1) for p in P[:5]]
        T=[np.diag((p%2)@A@(p%2).T)//2 for p in P[:5]]
        diags=np.array([np.diag(p) for p in P],dtype=np.int64)
        for j in range(5):
            assert np.array_equal(diags[2*j],E[j]%4)
            assert np.array_equal(diags[2*j+1],2*T[j]%4)
            C['mod4_even_odd_diagonal_pairs']+=1
        residues=[];survivors=[];full_lift=[];certificates=[]
        for a0 in SIX:
            a=np.array(a0,dtype=np.int64)
            # All 64 monic binary sextics, not merely row-sum annihilators.
            R=P[6]+sum((int(a[i])*P[i] for i in range(6)),np.zeros_like(A))
            if np.any(R%2):continue
            C['binary_matrix_annihilator_residues']+=1;residues.append(a0)
            B=E[3]+a[4]*E[2]+a[2]*E[1]+a[0]+2*(a[5]*T[2]+a[3]*T[1])
            B1=2*T[3]+a[5]*E[3]+a[3]*E[2]+a[1]*E[1]+2*(a[4]*T[2]+a[2]*T[1])
            assert np.all(B%2==0) and np.all(B1%2==0)
            assert np.array_equal(B%4,(diags[6]+a@diags[:6])%4)
            assert np.array_equal(B1%4,(diags[7]+a@diags[1:7])%4)
            even=in_span([np.ones(n,dtype=np.int64),E[1],E[2]],B//2)
            odd=in_span([E[1],E[2],E[3]],B1//2)
            # Independent brute-force check of the two diagonal shifts.
            brute=any(not np.any((diags[6]+(a+2*np.array(z))@diags[:6])%4) and
                      not np.any((diags[7]+(a+2*np.array(z))@diags[1:7])%4) for z in SIX)
            assert brute==(even and odd)
            if even and odd:survivors.append(a0)
            if not even:
                for i,j in combinations(range(n),2):
                    if E[1][i]%2==E[1][j]%2 and E[2][i]%2==E[2][j]%2 and (B[i]//2)%2!=(B[j]//2)%2:
                        certificates.append({'coefficients_low_to_high':a0,'vertices':[i,j],
                            'rows':[dict(degree=int(E[1][k]),e2=int(E[2][k]),e3=int(E[3][k]),
                                         t1=int(T[1][k]),t2=int(T[2][k]),residual_bit=int((B[k]//2)%2)) for k in (i,j)]})
                        break
            # Full matrix lift is an independent stronger control; diagonal rejection implies full rejection.
            full=in_span(P[:6],R//2)
            if full:full_lift.append(a0)
            assert not full or (even and odd)
            C['even_diagonal_rejected_residues']+=int(not even)
            C['odd_diagonal_rejected_residues']+=int(not odd)
            C['both_diagonal_lift_survivors']+=int(even and odd)
            C['full_matrix_lift_survivors']+=int(full)
        C['graphs']+=1;C['regular']+=int(d==Dmax)
        if residues:C['graphs_with_binary_matrix_annihilator']+=1
        if survivors:C['graphs_with_diagonal_lift']+=1
        if full_lift:C['graphs_with_full_matrix_lift']+=1
        if residues and not survivors:
            C['strict_graph_rejections']+=1
            if d==Dmax:C['strict_regular_graph_rejections']+=1
            if n in (d*d+d//2,d*d+d//2+1):
                controls.append(dict(n=n,d=d,max_degree=Dmax,graph6=nx.to_graph6_bytes(G,header=False).decode().strip(),
                                     binary_residues=residues,even_row_certificates=certificates))
                C['strict_nearest_band_rejections']+=1
    return {'counts':dict(C),'strict_nearest_band_controls':controls,'passed':True}
if __name__=='__main__':print(json.dumps(audit(),sort_keys=True,indent=2))
