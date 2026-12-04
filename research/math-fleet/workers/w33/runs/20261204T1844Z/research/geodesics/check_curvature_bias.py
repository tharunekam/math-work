#!/usr/bin/env python3
"""Exact finite cross-checks for direction bias and curvature inconsistency.

This enumerates all Q2/Q3 graphs. It is not a Lean certificate or a proof
of the asymptotic root. The general proof is in DIRECTION_CURVATURE_HALF_BOUND.md.
"""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
import json, platform, hashlib

def check(n):
    N=1<<n
    edges=[(x,x^(1<<i),i) for x in range(N) for i in range(n) if not x&(1<<i)]
    edge_index={(a,b):j for j,(a,b,i) in enumerate(edges)}
    faces=[]
    for i,j in combinations(range(n),2):
        for x in range(N):
            if x&((1<<i)|(1<<j)): continue
            y=x^(1<<i);z=x^(1<<j);w=x^(1<<i)^(1<<j)
            face=[edge_index[tuple(sorted(e))] for e in [(x,y),(x,z),(y,w),(z,w)]]
            faces.append((i,j,face))
    counts=Counter()
    thresholds=[Fraction(1,16),Fraction(1,8),Fraction(1,4),Fraction(1,2)]
    for mask in range(1<<len(edges)):
        selected=[(mask>>t)&1 for t in range(len(edges))]
        by_direction=[sum(selected[t] for t,(x,y,j) in enumerate(edges) if j==i) for i in range(n)]
        bias=[4*e-N for e in by_direction] # N times mean signed direction
        even=Counter();odd=Counter();full=False
        for i,j,face in faces:
            k=sum(selected[t] for t in face)
            (odd if k%2 else even)[i,j]+=1
            full |= k==4
        for direction_mask in range(1<<n):
            I=[i for i in range(n) if direction_mask>>i&1]
            M=sum(bias[i] for i in I)
            E=sum(even[i,j] for i,j in combinations(I,2))
            assert M*M <= N*N*len(I)+8*N*E
            counts['all_graph_coordinate_subset_bounds']+=1
        for weights in product(range(3),repeat=n):
            W=sum(weights[i]*bias[i] for i in range(n))
            E=sum(weights[i]*weights[j]*even[i,j] for i,j in combinations(range(n),2))
            assert W*W<=N*N*sum(a*a for a in weights)+8*N*E
            counts['all_graph_weighted_direction_bounds']+=1
        counts['all_graphs']+=1
        if full: continue
        counts['square_free_graphs']+=1
        for i,j in combinations(range(n),2):
            assert bias[i]+bias[j] <= 4*odd[i,j]
            counts['square_free_pair_bias_bounds']+=1
        positive_sum=sum(max(b,0) for b in bias)
        variance_numerator=sum(even[i,j]*odd[i,j] for i,j in combinations(range(n),2))
        assert positive_sum**3 <= n*positive_sum*N*N+16*n*N*variance_numerator
        counts['square_free_cubic_variance_bounds']+=1
        inconsistency=sum(min(even[i,j],odd[i,j]) for i,j in combinations(range(n),2))
        if inconsistency==0:
            I=[i for i in range(n) if bias[i]>0]
            assert all(even[i,j]==0 for i,j in combinations(I,2))
            M=sum(bias[i] for i in I)
            assert M*M<=N*N*len(I)
            assert sum(bias)<=M
            assert max(sum(bias),0)**2 <= n*N*N
            counts['direction_constant_curvature_graphs']+=1
        for t in thresholds:
            I=[i for i in range(n) if Fraction(bias[i],N)>t]
            for i,j in combinations(I,2):
                assert 2*t*even[i,j] <= min(even[i,j],odd[i,j])
                counts['threshold_pair_bounds']+=1
            M=sum(bias[i] for i in I)
            assert sum(bias) <= N*n*t+M
            assert M*M <= n*N*N+4*N*inconsistency/t
            # The preceding nonnegative high-bias sum controls the scalar excess.
            assert max(Fraction(sum(bias))-N*n*t,0)**2 <= n*N*N+4*N*inconsistency/t
            counts['threshold_scalar_bounds']+=1
    return {'dimension':n,**counts}

if __name__=='__main__':
    result={'command':'python3 w33-research/geodesics/check_curvature_bias.py','python':platform.python_version(),'exit_status':0,'results':[check(2),check(3)],'scope':'Exact finite verification of all graphs in dimensions2and3; supports the ordinary algebra but is neither a general Lean proof nor the unrestricted Erdos86 theorem.'}
    print(json.dumps(result,indent=2))
