#!/usr/bin/env python3
"""Exact graph/block ledgers and rational bounds for low-leave spectral capture.
No numerical eigenvalues. Spectral rank checked by exact rational DomainMatrix.
Requires networkx, numpy, sympy and erdos552_far_neighborhood_rounding_audit.py.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
import json
import networkx as nx
import numpy as np
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix
from erdos552_far_neighborhood_rounding_audit import projective, expand_triangles


def exact_rank(a):
    if not a.size: return 0
    return DomainMatrix.from_Matrix(Matrix(a.tolist())).rank()


def run():
    count=Counter(); examples=[]; strict=None
    controls=[(f'atlas-{i}',g) for i,g in enumerate(nx.graph_atlas_g()) if len(g)>1]
    controls += [(f'cycle-{i}',nx.cycle_graph(i)) for i in range(3,21)]
    controls += [('Petersen',nx.petersen_graph()),('Hoffman-Singleton',nx.hoffman_singleton_graph()),('nearest-band',nx.from_graph6_bytes(b'IAiAjQCKG'))]
    controls += [(f'plane-{q}-{inc}',projective(q,inc)) for q in (2,3,5,7,11) for inc in (False,True)]
    P=nx.petersen_graph(); controls += [(f'expanded-Petersen-{k}',expand_triangles(P,list(P)[:k])) for k in range(1,11)]
    for name,G in controls:
        n=len(G); A=nx.to_numpy_array(G,dtype=np.int64); g=A.sum(axis=1); d=int(g.min())
        if d==0:continue
        A2=A@A
        if np.any(A2-np.diag(g)>1):continue
        L=np.ones_like(A)+np.diag(g-1)-A2
        assert np.all((L==0)|(L==1)); ell=L.sum(axis=1)
        count['graphs']+=1; count['irregular']+=len(set(g.tolist()))>1
        count['nearest_band']+=n in (d*d+d//2,d*d+d//2+1)
        tr2=int(g.sum()); tr3=int(np.sum(A*A2)); tr4=int(np.sum(A2*A2))
        assert tr4==2*int(g@g)-tr2
        count['fourth_trace']+=1
        for D in sorted(set(g.tolist())):
            cls=np.flatnonzero(g==D)
            # full degree class, exact isolates, bounded leave subsets
            sets={tuple(cls.tolist())}
            for bound in (0,1,2,3):sets.add(tuple(i for i in cls if ell[i]<=bound))
            for H0 in sorted(sets):
                h=len(H0)
                if h<2 or h==n:continue
                H=np.array(H0,dtype=int); T=np.array([i for i in range(n) if i not in H0],dtype=int)
                s=D-1; X=A[np.ix_(T,H)]; gram=X.T@X
                assert int(np.sum(gram*gram))==int(np.sum(X.sum(axis=0)**2))+int(np.sum(X.sum(axis=1)*(X.sum(axis=1)-1)))
                count['rectangular_fourth']+=1
                # h times the projection onto the centered H-coordinates.
                P0=h*np.eye(h,dtype=np.int64)-np.ones((h,h),dtype=np.int64)
                R=(A2-s*np.eye(n,dtype=np.int64))[:,H]@P0
                LP=L[:,H]@P0
                assert np.array_equal(R,-LP)
                # squared Frobenius residual is exactly sum ell - norm L1_H^2/h.
                residual=F(int(np.sum(R*R)),h*h)
                closed=F(int(ell[H].sum()))-F(int(np.sum(L[:,H].sum(axis=1)**2)),h)
                assert residual==closed and 0<=residual<=int(ell[H].sum())
                count['centered_residual']+=1
                count['nonzero_residual']+=residual>0
                # Exact finite capture from the centered cross-block. Scale h out of the Gram.
                Z=X@P0; M=Z.T@Z; tr=int(np.trace(M)); sq=int(np.sum(M*M))
                assert tr>=0 and sq>=0
                if not np.any(ell[H]):
                    count['isolated_class_ledgers']+=1
                    assert residual==0
                    if n<=140:
                        rank=exact_rank(Z); mult=n-exact_rank(A2-s*np.eye(n,dtype=np.int64))
                        assert mult>=h-1+rank
                        assert tr*tr<=rank*sq
                        count['exact_rank_ledgers']+=1; count['strict_rank_gain']+=rank>0
                        # Finite signed cubic bound using Rayleigh lower bound on principal eigenvalue.
                        avg=F(tr2,n)
                        if avg*avg>s and s>=0:
                            B=max(F(0),avg*(avg*avg-s)-tr3)
                            E=F(tr4-2*s*tr2+n*s*s)-(avg*avg-s)**2
                            R2=F(tr2)-avg*avg-(h-1+rank)*s
                            Rold=F(tr2)-avg*avg-(h-1)*s
                            assert E>=0 and R2>=0 and B*B<=E*R2
                            count['finite_cubic_ledgers']+=1
                            count['strict_finite_cubic_budget']+=E*R2<E*Rold
                            if E*R2<E*Rold and B>0 and (strict is None or n>strict['N']):
                                strict=dict(graph=name,N=n,d=d,D=D,h=h,rank=rank,multiplicity=mult,old_budget=str(E*Rold),new_budget=str(E*R2),cubic_lower=str(B))
                        if rank>0 and (name.startswith('plane') or len(examples)<4):
                            examples.append(dict(graph=name,N=n,d=d,D=D,h=h,cross_rank=rank,exact_multiplicity=mult,lower=h-1+rank))
        # Finite exact bound on low leave class mean from degree row formula.
        u=g-d
        assert np.array_equal(ell,n-1-g*(d-1)-A@u)
        count['degree_row_ledgers']+=n
    for i in range(1,100):
        z=F(i,100); q=z*(1-z); r=(1-z)**3/(1-q)
        assert r==1-z-q/(1-q) and 0<=r<=1
        for j in range(21):
            a=F(j,100)
            prev=None
            for k in (1,2,5,10,20,50):
                gamma=F(k,100); b=z*a/gamma
                m=1-z+b-max(F(0),q-4*b)**2/(q*(1-q))
                assert m>=r
                if prev is not None: assert m<=prev
                prev=m
                count['rational_capture_ledgers']+=1
    for i in range(101):
        p=F(4999,10000)+F(i,1000000);a=F(1,2)-p; gamma=F(1,100);q=p*(1-p);b=p*a/gamma
        m=1-p+b-max(F(0),q-4*b)**2/(q*(1-q));K=F(3,2)-2*p
        assert F(2499,10000)<=q<=F(1,4) and b<=F(1,200)
        assert m<F(9,40) and K<=F(2501,5000)
        assert m*K < F(17,50)**2
        count['near_saturation_rational_ledgers']+=1
    assert F(1,2)*(F(1,2)**3/(1-F(1,4)))==F(1,12)
    return dict(counts=dict(sorted(count.items())),exact_rank_controls=examples,strict_cubic_control=strict,all_passed=True)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
