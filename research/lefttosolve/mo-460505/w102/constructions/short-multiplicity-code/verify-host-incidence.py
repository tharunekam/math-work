"""Verify the ternary point-plane incidence rank and complementary-solid rank.
Points are vector base-3 indices modulo sign, ordered by least of x and -x.
Linear algebra uses two integer bit planes for the coefficients 1 and 2.
"""
from collections import Counter
from itertools import product
import hashlib
import json
import random

DIM=7
Q=3**DIM
trits=[tuple(x//3**j%3 for j in range(DIM)) for x in range(Q)]
def pack(a):
    return sum(x*3**i for i,x in enumerate(a))
def plus(x,y):
    return pack(tuple((a+b)%3 for a,b in zip(trits[x],trits[y])))
neg=[pack([(-a)%3 for a in t]) for t in trits]
reps=[x for x in range(1,Q) if x<neg[x]]
pos={min(x,neg[x]):i for i,x in enumerate(reps)}
def subspace(generators):
    points={0}
    for v in generators:
        if v in points:
            return None
        points |= {plus(x,g) for x in points for g in (v,neg[v])}
    return sum(1<<pos[x] for x in points if x and x<neg[x])
def add(a,b):
    x1,x2=a
    y1,y2=b
    return ((x1&~(y1|y2))|(y1&~(x1|x2))|(x2&y2),
            (x2&~(y1|y2))|(y2&~(x1|x2))|(x1&y1))

class Basis:
    def __init__(self):
        self.rows={}
    def insert(self,vector):
        x,y=vector
        while x|y:
            first=(x|y)&-(x|y)
            b=self.rows.get(first)
            if b is None:
                self.rows[first]=(x,y) if x&first else (y,x)
                return True
            x,y=add((x,y), b[::-1] if x&first else b)
        return False
def random_basis(rng,k):
    while True:
        gen=tuple(rng.randrange(1,Q) for _ in range(k))
        row=subspace(gen)
        if row is not None:
            assert row.bit_count()==(3**k-1)//2
            return gen,row
def checksum(obj):
    return hashlib.sha256(json.dumps(obj,separators=(',',':')).encode()).hexdigest()

counts=Counter(sum(v) for v in product(range(3),repeat=7))
degree_dimensions={j:counts[j] for j in [0,2,4,6,8]}
assert list(degree_dimensions.values())==[1,28,161,357,357]
rng=random.Random(460505)
host_space=Basis()
host_rows=[]
host_witness=[]
host_trials=0
while len(host_rows)<sum(degree_dimensions.values()):
    host_trials+=1
    assert host_trials<=10000
    gen,row=random_basis(rng,3)
    if host_space.insert((row,0)):
        host_rows.append(row)
        host_witness.append(gen)
solids=Basis()
solids_witness=[]
solid_trials=0
while len(solids_witness)<357:
    solid_trials+=1
    assert solid_trials<=5000
    gen,S=random_basis(rng,4)
    disjoint=sum(1<<i for i,h in enumerate(host_rows) if h&S==0)
    if solids.insert((disjoint,0)):
        solids_witness.append(gen)
result=dict(field=3,vector_dimension=7,projective_points=len(reps),
            monomial_dimensions=degree_dimensions,seed=460505,
            sampled_projective_planes=host_trials,independent_plane_indicators=len(host_rows),
            plane_basis_generators_sha256=checksum(host_witness),
            sampled_projective_solids=solid_trials,independent_disjointness_tests=len(solids_witness),
            solid_basis_generators_sha256=checksum(solids_witness),
            independent_lower_degree_tests=sum(degree_dimensions.values())-1-len(solids_witness))
print(json.dumps(result,indent=2))
