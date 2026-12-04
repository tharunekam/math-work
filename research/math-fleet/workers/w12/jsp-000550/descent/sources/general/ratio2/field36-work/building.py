"""The point-line incidence graph of the 15 pairs and 15 matchings."""
import json
from itertools import combinations
from functools import reduce
from operator import xor
from pathlib import Path

folder=Path(__file__).resolve().parent
parts=list(combinations(range(6),2))
matches=sorted(set(tuple(sorted((a,b,c))) for a,b,c in combinations(parts,3) if len(set(a+b+c))==6))
flags=[(a,b) for a in parts for b in matches if a in b]
def rank(vs):
    piv={}
    for r in vs:
        while r and (i:=r.bit_length()-1) in piv:r^=piv[i]
        if r:piv[r.bit_length()-1]=r
    return len(piv)
P=[sum(1<<j for j,f in enumerate(flags) if f[0]==a) for a in parts]
L=[sum(1<<j for j,f in enumerate(flags) if f[1]==b) for b in matches]
assert len(flags)==45 and rank(P+L)==29
# P^t and L^t are the sums on fibers. V=L−PP^tL belongs to ker(P^t).
def trans(A,v):return sum(((a&v).bit_count()%2)<<i for i,a in enumerate(A))
def apply(A,v):return reduce(xor,(a for i,a in enumerate(A) if (v>>i)&1),0)
V=[l^apply(P,trans(P,l)) for l in L];Vaug=[V[j]^V[-1] for j in range(14)]
assert not any(trans(P,v) for v in V) and rank(Vaug)==14
assert rank(P+Vaug)==29
# Explicit inverse coefficient recovery on the augmentation summand.
nn=[trans(L,v) for v in V]
aug=[(1<<j)^(1<<14) for j in range(14)]
assert rank([apply(nn,v) for v in aug])==14
def power(A,k):
    B=[1<<i for i in range(len(A))]
    for _ in range(k):B=[apply(A,b) for b in B]
    return B
for d in range(1,101):
    inv=power(nn,d)
    if all(apply(inv,v)==v for v in aug):break
else:raise ValueError('unexpected order')
# Then nn^(d−1) L^t (I−PP^t) is a left inverse on augmentation.
lp=power(nn,d-1)
def comp(v):
    p=apply(P,trans(P,v));w=v^p
    return p^apply(V,apply(lp,trans(L,w)))
cols=[comp(1<<j) for j in range(45)]
assert rank(cols)==29 and all(comp(v)==v for v in cols)
out=dict(point_rank=rank(P),matching_rank=rank(L),augmentation_dimension=rank(Vaug),complement_dimension=rank(cols),inverse_exponent=d-1)
print(json.dumps(out));(folder/'building.json').write_text(json.dumps(out,indent=2)+'\n')
# Check the full complement and the two identities for the rank-14 summand.
from itertools import permutations
def is_five(g):
    a=next((i for i,z in enumerate(g) if z!=i),None)
    if a is None:return False
    b=a;n=0
    while True:
        b=g[b];n+=1
        if b==a:return n==5
imgs=[]
for g in permutations(range(6)):
    if not is_five(g):continue
    def pairimage(s):return tuple(sorted(g[k] for k in s))
    imgs.append([flags.index((pairimage(s),tuple(sorted(pairimage(w) for w in m)))) for s,m in flags])
assert len(imgs)==144
es=[reduce(xor,(1<<row[i] for row in imgs),0) for i in range(45)]
assert all(comp(1<<j)^es[j]==1<<j for j in range(45))
assert all(trans(L,c)==0 and trans(P,c)==0 for c in es)
assert all(apply(nn,apply(nn,v))==v for v in aug)
# Squareclass functors are contravariant, so also verify the transposed splitting.
assert all(apply(cols,1<<j)==sum((int(bool(cols[k] & (1<<j))))<<k for k in range(45)) for j in range(45))
out["all_complement_columns"]=45;out["matching_norm_inverse_on_augmentation"]="N^2 = I"
(folder/'building.json').write_text(json.dumps(out,indent=2)+'\n')
