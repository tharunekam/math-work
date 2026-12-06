from itertools import combinations,product
from collections import Counter
from functools import lru_cache
P=list(product(range(3),repeat=2));zero=0
add=lambda a,b:((P[a][0]+P[b][0])%3)*3+(P[a][1]+P[b][1])%3
neg=lambda a:((-P[a][0])%3)*3+(-P[a][1])%3
sm=lambda a,k:((P[a][0]*k)%3)*3+(P[a][1]*k)%3
mul=lambda a,b:((P[a][0]*P[b][0]-P[a][1]*P[b][1])%3)*3+(P[a][0]*P[b][1]+P[a][1]*P[b][0])%3
squares={mul(z,z) for z in range(9)}
assert squares=={0,1,2,3,6}
# Chart label is 9*d+c.
def cap(S,D=None):
 for x,y in combinations(S,2):
  a,b=x%9,y%9;d,e=x//9,y//9
  if d==e and add(a,neg(b)) in squares:return False
  if D is not None and add(a,neg(b))==sm(D,(d-e)%3):return False
 for x,y,z in combinations(S,3):
  if (x//9+y//9+z//9)%3==0 and add(add(x%9,y%9),z%9) in squares:return False
 return True
patterns={'through':set(),'disjoint':set()}
for C,B,D in product(squares-{0},range(9),range(9)):
 if B in {0,C,neg(C)}:continue
 R=frozenset(9*d+add(add(sm(B,j),sm(C,j*j)),sm(D,d)) for d,j in product(range(3),repeat=2))
 assert len(R)==9
 for three in combinations(R,3):
  if not cap(three,D):continue
  for extra in set(range(27))-R:
   S=frozenset((*three,extra))
   if cap(S,D):patterns['through'].add((tuple(sorted(R)),tuple(sorted(S)),-1))
for a,b in product(range(9),repeat=2):
 for e,f in P[1:]:
  L=[9*((e*x+f*y)%3)+add(add(sm(a,x),sm(b,y)),mul(3*x+y,3*x+y)) for x,y in P]
  R=frozenset(L);assert len(R)==8
  repeat=next(z for z,c in Counter(L).items() if c==2)
  # Simultaneous translation in the c-coordinate normalizes repeated label.
  R=frozenset(9*(z//9)+add(z%9,neg(repeat%9)) for z in R);repeat=9*(repeat//9)
  other=next(z for z in R if z//9==repeat//9 and z!=repeat)
  if P[other%9][1]!=0:continue # repeated-cell direction must equal q, horizontal
  for two in combinations([z for z in R if z//9!=repeat//9],2):
   three=(*two,repeat)
   if not cap(three):continue
   for extra in set(range(27))-R:
    S=frozenset((*three,extra))
    if cap(S):patterns['disjoint'].add((tuple(sorted(R)),tuple(sorted(S)),repeat))
print('patterns', {k:len(v) for k,v in patterns.items()},flush=True)
# Each pattern yields three independent cell signatures (R mask, S mask, repeated point).
# For a given J configuration, compute minimum feasible weight in each cell.
lines=[[sum(1<<i for i,(x,y) in enumerate(P) if (y if q==0 else x)==d) for d in range(3)] for q in range(2)]
@lru_cache(None)
def minw(r,s,rep,a,b,ma,mb):
 best=100
 for A in combinations(lines[0],a):
  if sum(bool(L&s) for L in A)!=ma:continue
  for B in combinations(lines[1],b):
   if sum(bool(L&s) for L in B)!=mb:continue
   used=r&~s;ok=True
   for L in (*A,*B):
    if (L&~s)&used:ok=False;break
    used|=L&~s
   if not ok:continue
   w=sum((sum(bool(L&(1<<i)) for L in (*A,*B))+bool(r&(1<<i))+int(i==rep)+1)//3 for i in range(9) if s>>i&1)
   best=min(best,w)
 return best
# Collapse exact patterns to signatures of attainable local line counts and weights.
# Precompute for each cell signature, all (a,b,ma,mb) feasible min weights.
@lru_cache(None)
def signature(r,s,rep):
 out=[]
 for a,b in product(range(4),repeat=2):
  if a and b and (a,b)!=(1,1):continue
  for ma in range(a+1):
   for mb in range(b+1):
    w=minw(r,s,rep,a,b,ma,mb)
    if w<100:out.append(((a,b,ma,mb),w,bool(s)))
 return tuple(out)
def sigpat(R,S,rep):
 return tuple(signature(sum(1<<(z%9) for z in R if z//9==d),sum(1<<(z%9) for z in S if z//9==d),rep%9 if rep>=0 and rep//9==d else -1) for d in range(3))
sigs={k:{sigpat(*v) for v in pp} for k,pp in patterns.items()}
print('signature counts',{k:len(v) for k,v in sigs.items()},signature.cache_info(),flush=True)
# index signatures by a,b,ma,mb triples; store Pareto-minimal required weight triples
index={}
for k,ss in sigs.items():
 I={}
 for p in ss:
  for z in product(*p):
   key=tuple(x[0] for x in z);w=tuple(x[1] for x in z);occupied=tuple(x[2] for x in z)
   I.setdefault(key,set()).add((w,occupied))
 index[k]={key:tuple(W) for key,W in I.items()}
print('index sizes',{k:len(v) for k,v in index.items()},flush=True)
# run same outer enumeration (not assuming previous 972; independent chart test from earlier 1080)
V=[(x,y,(x+y)%3,(x-y)%3) for x,y in P]
counts=Counter();hist=Counter();types=Counter()
for major in range(2):
 for ds in product(range(3),repeat=3):
  stable=[(major,ds[0]),(major,ds[1]),(1-major,ds[2])];n=Counter(stable)
  for F in range(2):
   for L in combinations(V,4):
    f={(t,d):n[t,d]+sum(row[t]==d for row in L)-1+(t==F) for t,d in product(range(4),range(3))}
    if min(f.values())<0 or any(sum(n[t,row[t]] for t in range(4))==3 for row in L):continue
    for bits in product((0,1),repeat=4):
     if all(bits):continue
     q=Counter(stable);qp=Counter()
     for bit,row in zip(bits,L):(q if bit else qp).update((t,row[t]) for t in range(4))
     if any(max(q[c],qp[c])>3 or (q[c] and qp[c] and q[c]+qp[c]!=2) for c in f):continue
     mixed={c for c in f if q[c] and qp[c]}
     if any(f[c]==0 for c in mixed):continue
     omit_options=[[t for t in range(4) if (t,row[t]) not in mixed] for row in L]
     new_types=set()
     for omit in product(*omit_options):
      ma=n.copy();mb=Counter()
      for bit,row,skip in zip(bits,L,omit):(ma if bit else mb).update((t,row[t]) for t in range(4) if t!=skip)
      lower=[0]*4;upper=[0]*4
      for (t,d),w in f.items():
       c=(t,d);m=ma[c]+mb[c]
       lo,hi=(1,3) if c in mixed else (max(m,int(w>0)),m+3-q[c]-qp[c]);hi=min(hi,2 if t<2 else 1)
       if lo>hi:break
       lower[t]+=lo;upper[t]+=hi
      else:
       if not all(lower[t]<=sz<=upper[t] for t,sz in enumerate((4,4,2,2))):continue
       # S is exact 4-cap in F. The signature enforces actual cap+J packing,
       # except that f>0 must also ensure some selected short in its cell.
       key=tuple((q[F,d],qp[F,d],ma[F,d],mb[F,d]) for d in range(3))
       weights=tuple(f[F,d] for d in range(3))
       for kind,I in index.items():
        if kind not in new_types and any(all(a<=b and (b==0 or o) for a,b,o in zip(w,weights,occupied)) for w,occupied in I.get(key,())):new_types.add(kind)
      if len(new_types)==2:break
     if new_types:counts['new']+=1;hist[F,sum(bits)]+=1;types[tuple(sorted(new_types))]+=1
print(dict(counts),dict(hist),dict(types),flush=True)

