from itertools import product,combinations
from collections import Counter
# Independent quotient ordering: normalize each nonzero vector by its last coordinate.
def canon(v):
 s=next(x for x in reversed(v) if x);return tuple(s*x%3 for x in v)
P=sorted({canon(v) for v in product(range(3),repeat=4) if any(v)})
E=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def dot(v,w):return sum(a*b for a,b in zip(v,w))%3
H={v:sum(1<<i for i,w in enumerate(P) if dot(v,w)==0) for v in P}
assert len(P)==40 and all(h.bit_count()==13 for h in H.values())
C=[v for v in P if v not in E[:3]];inside=[v for v in C if v[3]==0];outside=[v for v in C if v!=E[3]]
base=((1<<40)-1)^H[E[0]]^H[E[1]]^H[E[2]]
A=list(product(range(3),repeat=4));full=(1<<81)-1
M={(v,a):sum(1<<i for i,y in enumerate(A) if (dot(v,y)+a)%3==0) for v in C for a in range(3)}
axis=[[sum(1<<i for i,y in enumerate(A) if y[j]==a) for a in range(3)] for j in range(3)]
counts=Counter();ranks=Counter()
for k in (1,3,5):
 for prefix,pool in [((),inside),((E[3],),outside)]:
  for tail in combinations(pool,k-len(prefix)):
   active=prefix+tail;q=base
   for v in active:q^=H[v]
   counts['quotient']+=1
   if q.bit_count()!=28:continue
   counts['centre']+=1
   slices=[(q&H[v]).bit_count() for v in E[:3]]
   if any(x not in (6,8) for x in slices):continue
   counts['ray']+=1
   assert k==5 and slices==[8,8,8]
   # Normalize lifts of a maximal independent subset to zero by translating the affine dual coordinates.
   span={(0,0,0,0)};basis=[];free=[]
   for v in active:
    if v in span:free.append(v);continue
    basis.append(v);span={tuple((x+a*y)%3 for x,y in zip(w,v)) for w in span for a in range(3)}
   ranks[len(basis)]+=1
   mask=full
   for v in basis:mask^=M[v,0]
   for a in product(range(3),repeat=len(free)):
    y=mask
    for v,t in zip(free,a):y^=M[v,t]
    counts['lift_normalized']+=1
    if y.bit_count()!=30:continue
    counts['size30']+=1
    if all((y&m).bit_count()==10 for row in axis for m in row):counts['all_nine']+=1
print(counts,ranks)
assert counts['quotient']==59918 and counts['ray']==248 and counts['all_nine']==0
