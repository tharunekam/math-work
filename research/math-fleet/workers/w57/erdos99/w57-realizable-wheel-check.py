"""Finite checks of the local weighted wheel and separator arithmetic.
Not a proof checker for the planar geometry or the root theorem.
Run: python3 w57-realizable-wheel-check.py
"""
from itertools import product
from fractions import Fraction as Q
import json, sys
# I = singleton component outside S, S = separator, C = nonsingleton outside S.
# To permit a nonunit rim edge, an edge must have an S endpoint or two C endpoints.
# A good marked neighbor with a marked neighbor or an S neighbor has >=2 S neighbors.
counts = [0]*7
maxweights = [Q(0)]*7
for ring in product('ISC', repeat=6):
    pairs = [(ring[i],ring[(i+1)%6]) for i in range(6)]
    if not any('S' in pair or pair==('C','C') for pair in pairs):
        continue
    j=ring.count('I')
    w=sum((Q(1,2) if ring[(i-1)%6] in 'IS' or ring[(i+1)%6] in 'IS' else Q(1)) for i in range(6) if ring[i]=='I')
    assert w<=Q(5,2),(ring,w)
    counts[j]+=1
    maxweights[j]=max(maxweights[j],w)
# Verify the algebra from slack W+o+4e<=d and wheel weight,
# allowing both types of bad vertices. Bound every possible deficit by rational arithmetic.
checks=0
for s,bS,bI,o,e,W in product(range(7), repeat=6):
    if bS>s or s-bS>W: continue
    d=W+o+4*e
    b=bS+bI
    tmax=(5*(s-bS))//2+6*bS+bI
    assert 2*(tmax+o-s)<=3*d+10*b
    checks+=1
assert Q(4,11)-Q(8,11)*Q(1,25)==Q(92,275)>Q(1,3)
print(json.dumps({'python':sys.version.split()[0],'ring_patterns_total':3**6,'admissible_patterns':sum(counts),'counts_by_singleton_count':counts,'maximum_weight_by_singleton_count':list(map(str,maxweights)),'separator_arithmetic_cases':checks,'discrepancies':0},indent=2))
