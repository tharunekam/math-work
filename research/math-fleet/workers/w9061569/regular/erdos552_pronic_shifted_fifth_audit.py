"""Exact controls for the shifted signed fifth-moment obstruction (not a root proof)."""
import json
from fractions import Fraction
import networkx as nx
import numpy as np


def polarity(q):
    points = [(1, a, b) for a in range(q) for b in range(q)]
    points += [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    g = nx.empty_graph(len(points))
    for i, x in enumerate(points):
        for j, y in enumerate(points[:i]):
            if sum(a*b for a, b in zip(x,y)) % q == 0:
                g.add_edge(i, j)
    return g


def run():
    counts = dict(graphs=0, irregular=0, graph_rows=0, negative_signed_moments=0,
                  tight_negative_moments=0, positive_shifted_moments=0,
                  large_surplus_graphs=0, negative_diagonal_rows=0,
                  opposite_support_checks=0, mixed_sign_rows=0, trace_ledgers=0,
                  root_term_checks=0, centering_checks=0, residual_bound_checks=0)
    controls = []
    graphs = nx.graph_atlas_g() + [polarity(q) for q in (2,3,5,7)]
    graphs += [nx.cycle_graph(5), nx.cycle_graph(6), nx.petersen_graph(),
               nx.complete_graph(3), nx.from_graph6_bytes(b'Iu?gqWcCg')]
    for g in graphs:
        N = len(g)
        if N == 0:
            continue
        A = nx.to_numpy_array(g, dtype=np.int64)
        A2 = A @ A
        deg = A.sum(axis=1)
        d = int(deg.min())
        if np.any(A2 - np.diag(deg) > 1):
            continue
        u = deg-d
        J = np.ones((N,N), dtype=np.int64)
        M = d*np.eye(N, dtype=np.int64)-A2-A
        F = J+M
        T = int(np.trace(A @ A2))
        S = int(np.trace(A @ F @ F))
        assert int(np.trace(A @ F)) == -T
        assert S >= -T and int(np.trace(F)) == N-int(u.sum())
        counts['graphs'] += 1
        counts['irregular'] += int(bool(u.any()))
        counts['large_surplus_graphs'] += int(u.max()>1)
        counts['negative_diagonal_rows'] += int((u>1).sum())
        counts['negative_signed_moments'] += int(S<0)
        counts['tight_negative_moments'] += int(S == -T and T>0)
        counts['positive_shifted_moments'] += int(S+T>0)
        if S<0 and len(controls)<4:
            controls.append(dict(order=N, minimum_degree=d, T=T, S=S,
                                 graph6=nx.to_graph6_bytes(g,header=False).decode().strip()))
        for v in range(N):
            col = F[:,v]
            p = ((col==1) & (np.arange(N)!=v)).astype(np.int64)
            n = ((col==-1) & (np.arange(N)!=v)).astype(np.int64)
            b = np.zeros(N, dtype=np.int64); b[v]=1-u[v]
            q = int(n.sum())
            assert np.array_equal(col,p-n+b)
            assert int(n@A@n)==q and int(p@A@p)>=0
            assert int(p@A@n)==int(n@A@p)==0
            assert int(p@A@b)==int(b@A@p)==int(b@A@b)==0
            assert int(n@A@b)==int(b@A@n)==int((1-u[v])*q)
            assert int(col@A@col)==int(p@A@p+(2*u[v]-1)*q)
            counts['graph_rows']+=1
            counts['mixed_sign_rows']+=int(p.any() and n.any())
            counts['opposite_support_checks']+=int(p.sum()*n.sum())
        for L in (1,2,3,d+1):
            lhs=int(np.trace(A@(F@F-L*F)))
            rhs=int(np.trace(A@(M@M-L*M)))+int(np.sum(A@(2*M+(N-L)*np.eye(N,dtype=np.int64))))
            assert lhs==rhs==S+L*T and lhs>=0
            counts['trace_ledgers']+=1
    for d in range(1,151):
        for x in range(-30,31):
            c=x*(1-x); m=d-x*x-x; L=d+c
            assert x*m*(m-L)==-2*x*x*m
            counts['root_term_checks']+=1
        for x in range(-2*d,2*d+1):
            # Exact rational form of the limiting box bound, with finite slack.
            if x*x > Fraction(5,2)*d:
                continue
            m0=d-x*x
            assert abs(m0)<=Fraction(3,2)*d
            assert abs(m0-Fraction(d,2))<=2*d
            assert (x*m0*(m0-Fraction(d,2)))**2<=Fraction(45,2)*d**5
            counts['residual_bound_checks']+=1
    for N in (1,5,19,101):
        for w in (Fraction(0),Fraction(1,11),Fraction(1,2),Fraction(10,11),Fraction(1)):
            for x in range(-10,11):
                for M in (-100,-3,0,1,23):
                    for L in (1,2,17):
                        a=x*(M*M-L*M)+N*w*x*(2*M+N-L)
                        b=x*(M+N)*(M+N-L)+(w-1)*x*N*(2*M+N-L)
                        assert a==b
                        counts['centering_checks']+=1
    return dict(counts=counts,negative_controls=controls,passed=True,
                scope='Overlapping small graph controls, exact integer matrices and rational scalar identities; not large near-band graph realizations.')

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
