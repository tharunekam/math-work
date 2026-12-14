from collections import Counter
from math import gcd
from functools import reduce
A=[[[-10,-9],[-9,1],[-1,-10],[1,10],[9,-1],[10,9],[-19,-8],[-11,-19]],[[-27,-20],[-20,7],[-7,-27],[7,27],[20,-7],[27,20],[-47,-13],[-34,-47]]]
B=[[[4,-9],[-9,-13],[13,4],[-13,-4],[9,13],[-4,9],[-5,-22],[17,-5]],[[-9,14],[14,23],[-23,-9],[23,9],[-14,-23],[9,-14],[5,37],[-32,5]]]
P=[[7,13],[19,31]]
def diff(a,b):return (a[0]-b[0],a[1]-b[1])
def norm(z):x,y=z;return ((2*x-y)**2+3*y*y)//4
assert len(set(map(tuple,sum(A,[])+sum(B,[]))))==32
h=Counter(norm(diff(a,b)) for a in sum(A,[]) for b in sum(B,[]))
assert len(h)==73 and reduce(gcd,h)==1 and 13 in h and 19 in h
for i,a in enumerate(A):
 for j,b in enumerate(B):
  d={diff(x,y) for x in a for y in b};assert len(d)==64 and all(norm(z)%P[i][j]==0 for z in d)
print({'edges':sum(h.values()),'palette':len(h),'gcd':reduce(gcd,h),'activity':[sum(c for k,c in h.items() if k%p==0) for p in [7,13,19,31]],'pair_vectors':[64]*4})
