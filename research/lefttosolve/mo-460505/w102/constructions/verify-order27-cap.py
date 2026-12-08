from itertools import product, combinations, combinations_with_replacement
V=list(product(range(3),repeat=3)); zero=(0,0,0)
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple(-x%3 for x in a)
def norm(a):return a if next(x for x in a if x)==1 else neg(a)
def g(a):x,y,z=a;return ((x+y+z)%3,(y+2*z)%3,z)
def mul(a,b,c):
 t=[0]*5
 for i in range(3):
  for j in range(3):t[i+j]+=a[i]*b[j]
 for i in (4,3):t[i-2]+=t[i];t[i-3]+=c*t[i]
 return tuple(x%3 for x in t[:3])
P={norm(v) for v in V if v!=zero}; a=(1,0,0)
Q=[]
for C in combinations(sorted(P),4):
 if a not in C or {norm(g(v)) for v in C}!=set(C):continue
 if any(norm(add(x,y)) in C or norm(add(x,neg(y))) in C for x,y in combinations(C,2)):continue
 Q.append(C)
orb=[];left=set(V)
while left:
 v=min(left);O={v,g(v),g(g(v))};left-=O;orb.append(O)
for c in (1,2):
 sq={neg(mul(v,v,c)) for v in V if v!=zero and v[2]==0}
 outside={neg(mul(v,v,c)) for v in V if v[2]!=0}
 assert len(sq)==4 and len(outside)==9 and not sq&outside
 for C in Q:
  A4=[];best=0
  for mask in range(1<<len(orb)):
   A=set().union(*(O for i,O in enumerate(orb) if mask>>i&1))
   if len(A)<4:continue
   if any(norm(add(x,neg(y))) in C for x,y in combinations(A,2)):continue
   if any(add(add(x,y),z)==zero for x,y,z in combinations(A,3)):continue
   if any(add(add(x,y),z) in sq for x,y,z in combinations_with_replacement(sorted(A),3)):continue
   best=max(best,len(A))
   if len(A)==4:A4.append(A)
  count=0
  for A,B,C1 in product(A4,repeat=3):
   if all(add(add(x,y),z) not in outside for x,y,z in product(A,B,C1)):
    count+=1; print('candidate',A,B,C1)
  print(c,C,'max',best,'A4',len(A4),'triples',count)
