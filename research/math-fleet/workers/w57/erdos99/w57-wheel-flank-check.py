"""Finite arithmetic checks for the sharpened w57 full-wheel estimate.
Run: python3 w57-wheel-flank-check.py
"""
from itertools import product
from fractions import Fraction as Q
import json, sys
counts=[0]*7
maxweights=[Q(0)]*7
for ring in product('ISC', repeat=6):
    pairs=[(ring[i],ring[(i+1)%6]) for i in range(6)]
    if not any('S' in pair or pair==('C','C') for pair in pairs):
        continue
    j=ring.count('I')
    w=sum(Q(1,1+(ring[(i-1)%6] in 'IS')+(ring[(i+1)%6] in 'IS')) for i in range(6) if ring[i]=='I')
    assert w<=2,(ring,w)
    counts[j]+=1
    maxweights[j]=max(maxweights[j],w)
assert maxweights==[Q(0),Q(1),Q(2),Q(2),Q(5,3),Q(5,3),Q(0)]
checks=0
for s,bS,bI,o,e,W in product(range(7), repeat=6):
    if bS>s or s-bS>W: continue
    d=W+o+4*e
    b=bS+bI
    tmax=2*(s-bS)+6*bS+bI
    assert tmax+o-s<=d+5*b
    checks+=1
assert (3-Q(7,25))/8==Q(17,50)>Q(1,3)
print(json.dumps({'python':sys.version.split()[0],'ring_patterns_total':3**6,'admissible_patterns':sum(counts),'counts_by_singleton_count':counts,'maximum_weight_by_singleton_count':list(map(str,maxweights)),'separator_arithmetic_cases':checks,'discrepancies':0},indent=2))
