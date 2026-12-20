from itertools import product, combinations
from collections import Counter
P=[p for p in product(range(3),repeat=4) if next((x for x in p if x),0)==1]
H=[sum(1<<j for j,w in enumerate(P) if sum(a*b for a,b in zip(v,w))%3==0) for v in P]
d=[P.index(tuple(int(i==j) for i in range(4))) for j in range(3)]
C=[i for i in range(40) if i not in d]; inside=[i for i in C if P[i][3]==0]; normal=P.index((0,0,0,1));rest=[i for i in C if i!=normal]; base=((1<<40)-1)^H[d[0]]^H[d[1]]^H[d[2]]
count=Counter();hist=Counter();surv=[]
for k in [1,3,5]:
 for choices,fixed in [(combinations(inside,k),()),(combinations(rest,k-1),(normal,))]:
  for subset in choices:
   active=fixed+subset;s=base
   for i in active:s^=H[i]
   count['total']+=1
   if s.bit_count()!=28:continue
   count['centre']+=1
   q=tuple((s&H[i]).bit_count() for i in d)
   if not all(x in (6,8) for x in q):continue
   count['ray']+=1;hist[k,q]+=1
   cs=[i for i in range(40) if not(s>>i&1) and all((H[j]>>i&1)==(q[l]==6) for l,j in enumerate(d))]
   if cs:count['collision']+=1;surv.append((active,cs))
print(count,hist,flush=True)
# PG(4,3), normalized with z=(1,0,0,0,0), all other points (a,direction).
V=[(1,0,0,0,0)]+[(a,)+p for p in P for a in range(3)]
F=[sum(1<<j for j,w in enumerate(V) if sum(a*b for a,b in zip(v,w))%3==0) for v in V]
assert len(V)==121 and all(x.bit_count()==40 for x in F)
T=[1+3*i+a for i in d for a in range(3)];base5=F[0]
for i in T:base5^=F[i]
# multiplicities of B directions are 0..3, odd iff active, total 5.
# Add (5-k)/2 distinct doubled directions, each can be active (then all 3 lifts).
for active,cs in surv:
 A=set(active);k=len(A)
 for doubled in combinations(C,(5-k)//2):
  D=set(doubled);dirs=sorted(A|D)
  t=[(i in A)+2*(i in D) for i in dirs]
  for lifts in product(*(list(combinations(range(3),n)) for n in t)):
   B=[1+3*i+a for i,ls in zip(dirs,lifts) for a in ls];Y=base5
   assert len(B)==5
   for i in B:Y^=F[i]
   count['lift_total']+=1
   if Y.bit_count()!=58:continue
   count['size58']+=1
   if (Y&F[0]).bit_count()!=28:raise AssertionError('centre')
   # all possible collision points in H_z are (0,P[c]) in V
   for c in cs:
    cc=1+3*c; assert not(Y>>cc&1)
    count['collision_test']+=1
    # correction 2*indicator(cc lies in H_x)
    def corrected(x):return (Y&F[x]).bit_count()+2*(F[x]>>cc&1)
    if any(corrected(i)!=18 for i in T):continue
    count['singleton_pass']+=1
    if any(corrected(i)!=24 for i in B):continue
    count['B_pass']+=1
    other=[corrected(i) for i in range(1,121) if i not in T and i not in B]
    if any(x not in (15,21) for x in other):continue
    count['hist_pass']+=1
    print('SURVIVOR',active,B,cc,flush=True)
print(count)
