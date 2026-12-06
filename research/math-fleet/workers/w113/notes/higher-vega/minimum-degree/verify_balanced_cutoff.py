"""Finite sharpness example for the balanced C5 extension threshold."""
from itertools import permutations, product
from fractions import Fraction as F
from hashlib import sha256
import json

# 0,1,2,3,4 form the cycle; 5 is the second copy of class 0.
edges={(0,1),(1,2),(2,3),(3,4),(0,4),(1,5),(4,5),(0,6),(2,6),(5,7),(3,7),(6,7)}
w=[1,2,2,2,2,1,0,0]
V=range(8)
def near(i,j):return tuple(sorted((i,j))) in edges
assert not any(near(i,j) and near(i,k) and near(j,k) for i in V for j in range(i) for k in range(j))
deg=[sum(w[j] for j in V if near(i,j)) for i in V]
assert min(deg)==3 and sum(w)==10
assert [sum(w[i] for i in (0,5))]+w[1:5]==[2]*5
def c5(a,b):return (a-b)%5 in (1,4)
assert all(near(i,j)==c5((0,1,2,3,4,0)[i],(0,1,2,3,4,0)[j]) for i in range(6) for j in range(6))
# Rotate the target to put vertex 0 at zero. Every possible map is tested.
colors=0;good=0
for t in product(range(5),repeat=7):
    p=(0,)+t;colors+=1
    good+=all(c5(p[i],p[j]) for i,j in edges)
assert good==0
# This obstruction is exactly the eight-vertex Andrasfai graph (the Wagner graph).
def wagner(a,b):return (a-b)%8 in (3,4,5)
iso=next(p for p in permutations(V) if all(near(i,j)==wagner(p[i],p[j]) for i in V for j in range(i)))
print(json.dumps({"edges":sorted(edges),"integer_weights":w,"weighted_degrees_tenths":deg,
    "minimum_weighted_degree":"3/10","target_maps_up_to_rotation":colors,"homomorphisms":good,
    "isomorphism_to_andrasfai_index_three":iso},indent=2))
