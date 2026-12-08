from itertools import product,combinations
# Chart x6=1, so exterior projective points are affine six-vectors.
A=list(product(range(3),repeat=6)); ai={a:i for i,a in enumerate(A)}
def T(a):return tuple((a[i]+a[i+1])%3 for i in range(5))+((a[5]+1)%3,)
def norm(a):
 c=next(x for x in a if x);return tuple(c*x%3 for x in a)
O=[]; where={}
for a in A:
 if a in where:continue
 orb=[];b=a
 while b not in where:
  where[b]=len(O);orb.append(b);b=T(b)
 assert b==a and len(orb)==9
 O.append(orb)
assert len(O)==81
# Enumerate F3 quadrangles using projective triple dependence via determinant.
P=sorted({norm(x) for x in product(range(3),repeat=3) if any(x)})
def det(a,b,c):return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
Q=[set(q) for q in combinations(P,4) if all(det(*x) for x in combinations(q,3)) and {norm(((a+b)%3,(b+c)%3,c)) for a,b,c in q}==set(q)]
assert len(Q)==3
# Enumerate every unordered pair of affine points. Its unique affine third
# is -a-b; its point at infinity is the normalized difference a-b.
tr=set(); intrinsic=set(); pair=[set() for _ in Q]; one=[set() for _ in Q]
for a,b in combinations(A,2):
 i,j=where[a],where[b]; c=tuple((-x-y)%3 for x,y in zip(a,b));k=where[c]
 s=tuple(sorted({i,j,k}))
 if len(s)==1:intrinsic.add(s[0])
 elif len(s)==2:
  for p in pair:p.add(s)
 else:tr.add(s)
 d=norm(tuple((x-y)%3 for x,y in zip(a,b)))
 if any(d[3:]):continue
 for n,q in enumerate(Q):
  if d[:3] in q:
   if i==j:one[n].add(i)
   else:pair[n].add(tuple(sorted((i,j))))
assert not intrinsic and not any(one)
assert len(tr)==8937 and all(len(x)==567 for x in pair)
tri=[[0]*81 for _ in O]
for i,j,k in tr:
 tri[i][j]|=1<<k;tri[j][i]|=1<<k;tri[i][k]|=1<<j;tri[k][i]|=1<<j;tri[j][k]|=1<<i;tri[k][j]|=1<<i
for n,edges in enumerate(pair):
 ban=[0]*81
 for i,j in edges:ban[i]|=1<<j;ban[j]|=1<<i
 nodes=0
 # Independent branch order: choose the largest remaining index first.
 def rec(mask,chosen):
  global nodes
  nodes+=1
  need=12-len(chosen)
  if need==0:return chosen
  while mask.bit_count()>=need:
   i=mask.bit_length()-1;mask^=1<<i
   child=mask&~ban[i]
   for j in chosen:child&=~tri[i][j]
   res=rec(child,chosen+(i,))
   if res is not None:return res
  return None
 ans=rec((1<<81)-1,())
 print(f'quadrangle {n}: pairs {len(edges)}, triples {len(tr)}, nodes {nodes}, target12 {ans}')
 assert ans is None
