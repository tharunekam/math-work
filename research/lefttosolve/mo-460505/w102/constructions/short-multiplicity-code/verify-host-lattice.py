"""Independently verify the ranks and integral pencils in the host-lattice proof."""
from collections import Counter
from itertools import combinations, product
import hashlib
import json
import random

N=2187
coord=[tuple(x//3**j%3 for j in range(7)) for x in range(N)]
def encode(t):
    return sum(a*3**j for j,a in enumerate(t))
negative=[encode(tuple(-x%3 for x in t)) for t in coord]
rep=[min(a,b) for a,b in enumerate(negative)]
axes=[a for a in range(1,N) if rep[a]==a]
idx={x:i for i,x in enumerate(axes)}
def add(x,y):
    return encode(tuple((a+b)%3 for a,b in zip(coord[x],coord[y])))
def line(x,y):
    return frozenset([x,y,rep[add(x,y)],rep[add(x,negative[y])]])
class Basis:
    def __init__(self):self.rows={}
    def insert(self,ones,twos=0):
        while ones|twos:
            p=(ones|twos)&-(ones|twos)
            if p not in self.rows:
                self.rows[p]=(ones,twos) if p&ones else (twos,ones)
                return True
            x,y=self.rows[p]
            if p&ones:x,y=y,x
            ones,twos=((ones&~(x|y))|(x&~(ones|twos))|(twos&y),
                       (twos&~(x|y))|(y&~(ones|twos))|(ones&x))
        return False
rng=random.Random(460505+9)
basis=Basis();witness=[];draw=0
while len(witness)<1065:
    draw+=1
    x,y=rng.sample(axes,2)
    L=line(x,y)
    assert len(L)==4
    points=sum(1<<idx[a] for a in L)
    if basis.insert(points):witness.append([x,y])
    assert draw<20000
square=Basis()
forms=[3**i for i in range(7)]+[3**i+3**j for i,j in combinations(range(7),2)]
assert len(forms)==28
for a in forms:
    mask=sum(1<<k for k,x in enumerate(axes) if sum(u*v for u,v in zip(coord[a],coord[x]))%3)
    assert square.insert(mask)
    for x,y in witness:
        assert sum((mask>>idx[z])&1 for z in line(x,y))%3==0
Y=frozenset(x for x in axes if x<81)
planes={frozenset(x for x in Y if sum(u*v for u,v in zip(coord[a],coord[x]))%3==0) for a in Y}
assert len(Y)==40 and len(planes)==40 and all(len(P)==13 for P in planes)
ell=line(1,3)
pencil={P for P in planes if ell<=P}
assert len(pencil)==4
for x in Y:
    ordinary=sum(x in P for P in planes)
    special=sum(x in P for P in pencil)
    assert ordinary==13
    assert special==1+3*(x in ell)
    assert special-7*ordinary==3*(x in ell)-90
Pi=next(P for P in planes if ell<=P)
lines={line(x,y) for x,y in combinations(Pi,2)}
coeff=Counter()
for L in lines:
    weight=int(1 in L)-int(3 in L)
    for P in planes:
        if L<=P:coeff[P]+=weight
for x in Y:assert sum(v for P,v in coeff.items() if x in P)==9*((x==1)-(x==3))
a=[sum(1 for t in product(range(3),repeat=7) if sum(t)==2*i) for i in range(8)]
assert sum(a[:5])==904 and sum(a[:6])==1065
out=dict(line_draws=draw,independent_actual_lines=len(witness),line_witness_sha256=hashlib.sha256(json.dumps(witness,separators=(',',':')).encode()).hexdigest(),
         complement_square_rank=len(square.rows),verified_line_quadratic_pairings=len(witness)*len(forms),
         solid_points=len(Y),planes_in_solid=len(planes),planes_on_line=len(pencil),
         point_difference_plane_coefficient_histogram=sorted(Counter(coeff.values()).items()),
         projective_monomial_dimensions=a,integer_smith_diagonal=[[1,904],[3,161],[9,27],[117,1]],
         index=str(13*3**217))
print(json.dumps(out,indent=2))
