#!/usr/bin/env python3
"""Exact integer-grid regression for the rectangle in PHASE-WEIGHTED-REFILL.md.
Not a search over all phases or a Lean verification.
"""
import json, sys, hashlib
from collections import Counter
from itertools import combinations
from pathlib import Path

A = [(0, 0), (2, 0), (2, 1), (0, 1)]
D_EDGES = [(0, 2), (1, 3)]

def subsets(v):
    return [set(c) for k in range(len(v)+1) for c in combinations(v,k)]

def candidates(L, p, q):
    # Physical coordinates are x/(2L), y*sqrt(3)/(2L).
    out = []
    for i in range(-4, 5):
        for j in range(-2, 4):
            x = 2*p+q+(2*i+j)*L
            y = q+j*L
            if 0 < x < 4*L and y > 0 and 3*y*y < 4*L*L:
                out.append((x,y))
    return out

def conflict(L, P, a):
    x,y = P
    u,v = a
    z = (x-2*L*u)**2 + 3*y*y
    if v == 0:
        return z < 4*L*L
    # z < 4 L y sqrt(3); both sides nonnegative.
    return z*z < 48*L*L*y*y

def matching(X, Q, adj):
    owner = {}
    def augment(i,seen):
        for j in range(len(Q)):
            if j in seen or not adj[i,j]:
                continue
            seen.add(j)
            if j not in owner or augment(owner[j],seen):
                owner[j] = i
                return True
        return False
    return sum(augment(i,set()) for i in sorted(X))

covers = [H for H in subsets(list(range(4))) if all(i in H or j in H for i,j in D_EDGES)]
hist = Counter(); phases = matching_checks = subset_checks = improving = 0
witness = None
for L in range(2,25):
    for p in range(L):
        for q in range(L):
            Q = candidates(L,p,q)
            phases += 1
            hist[len(Q)] += 1
            # Independent exact lattice row count, using horizontal positions mod 1.
            count = 0
            for j in (0,1):
                y = q+j*L
                if y > 0 and 3*y*y < 4*L*L:
                    count += 1 if (2*p+q+j*L)%(2*L)==0 else 2
            assert len(Q)==count
            # Candidate separation: squared differences at denominator (2L)^2.
            assert all((x-u)**2+3*(y-v)**2>=4*L*L for (x,y),(u,v) in combinations(Q,2))
            adj = {(i,j):conflict(L,P,a) for i,a in enumerate(A) for j,P in enumerate(Q)}
            phase_improves = False
            for H in covers:
                X = set(range(4))-H
                via_match = len(X)+len(Q)-matching(X,Q,adj)
                via_delete = 0
                for S in subsets(sorted(X)):
                    surviving = X-S
                    compatible = sum(not any(adj[i,j] for i in surviving) for j in range(len(Q)))
                    via_delete = max(via_delete,len(surviving)+compatible)
                    subset_checks += 1
                assert via_match==via_delete
                matching_checks += 1
                phase_improves |= via_match>=4
            if phase_improves:
                improving += 1
                if witness is None:
                    witness = dict(L=L,p=p,q=q,Q=Q)
assert witness is not None and hist[4]>0
# Exact numerical parts of the Fejer estimate: 2<3sqrt(3)/2,
# a=2/sqrt(3)-1>1/7, and outside mass <7/18 imply count>3.
assert 16<27 and 49>48 and 29>27
receipt = dict(python=sys.version.split()[0], source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), denominator_range=[2,24], phases=phases, phase_count_histogram=dict(sorted(hist.items())), vertex_covers=len(covers), matching_vs_deletion_checks=matching_checks, explicit_deletion_subsets=subset_checks, improving_sampled_phases=improving, first_witness=witness, arithmetic='exact integers; square-root comparisons by squaring nonnegative sides', status='passed', scope='one four-point nonoptimizer; sampled phases, not full optimizer search or Lean proof')
print(json.dumps(receipt,indent=2))
