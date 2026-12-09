import itertools as it,json
from collections import defaultdict
T=json.load(open('pair-label-pack-tables.json'))
def mod(x):return x%3
def neg(x):return (-x%3)+3*(-(x//3)%3)
def sub(x,y):return ((x%3-y%3)%3)+3*((x//3-y//3)%3)
def direction(x):return min(x,neg(x))
def apply(M,x):
 a,b,c,d=M;u,v=x%3,x//3
 return (a*u+b*v)%3+3*((c*u+d*v)%3)
def tup(s):return tuple(map(int,s.split(',')))
def pair(s):return tuple(sorted(map(tup,s.split(';'))))
GL=[x for x in it.product(range(3),repeat=4) if (x[0]*x[3]-x[1]*x[2])%3]
assert len(GL)==48
# For each physical direction d and signed A triple, allowable signed B triples/pairs.
S=defaultdict(set);P=defaultdict(set)
for row in T:
 a,b=row['a'],row['b'];D=(b,-a,1 if a else 0,0 if a else 1)
 for M in GL:
  inv={apply(M,x):x for x in range(9)}
  back={apply(D,apply(M,x)):x for x in range(9)}
  A=tuple(sorted(inv[x] for x in tup(row['rep'])))
  t=direction(inv[a+3*b]); key=(t,A)
  for B in row['single']:S[key].add(tuple(sorted(back[x] for x in tup(B))))
  for B in row['pairs']:P[key].add(tuple(sorted(tuple(sorted(back[x] for x in L)) for L in pair(B))))
triples=list(it.combinations(range(1,9),3)); dirs=(1,3,4,5)
def counts(G):
 return tuple(sum(t.count(x) for t in G) for x in range(9))
def capacity(G):
 n=counts(G);return all(n[x]+n[neg(x)]<=3 for x in dirs)
doubles=[G for G in it.combinations_with_replacement(triples,2) if capacity(G)]
G={1:[(t,) for t in triples],2:doubles}
counts_cache={x:counts(x) for size in G.values() for x in size}
def compat(A,B,d):
 n,m=counts_cache[A],counts_cache[B]
 if any(n[i]+m[i]>3 or (n[i] and m[i] and direction(i)!=d) for i in range(1,9)):return False
 def one(A,B):return all((B if len(B)==2 else B[0]) in (P if len(B)==2 else S)[d,t] for t in A)
 return one(A,B) and one(B,A)
# Construct adjacency from the small directed lookup rather than from quadratic exhaustive scan.
# Validate all single-to-single edges and all candidate double rows in the same exact predicate.
D={}
for d in dirs:
 for n,m in ((1,1),(1,2),(2,1),(2,2)):
  index={a:i for i,a in enumerate(G[m])}; edges=[]
  for A in G[n]:
   poss=None
   for t in A:
    q={(u,) for u in S[d,t]} if m==1 else P[d,t]
    poss=q if poss is None else poss&q
   edges.append({index[B] for B in poss if B in index and compat(A,B,d)})
  D[d,n,m]=edges
print('groups',len(G[1]),len(G[2]),'edges',{str(k):sum(map(len,v)) for k,v in D.items()})

def census(stabs,sizes):
 edges={(i,j):D[direction(sub(stabs[j],stabs[i])),sizes[i],sizes[j]] for i in range(len(stabs)) for j in range(i+1,len(stabs))}
 hits=0; first=None; nodes=[0]*(len(stabs)+1)
 def go(chosen,allowed,c):
  nonlocal hits,first
  i=len(chosen);nodes[i]+=1
  if i==len(stabs):
   hits+=1
   if first is None:first=[G[sizes[j]][q] for j,q in enumerate(chosen)]
   return
  for x in sorted(allowed[0]):
   count=counts_cache[G[sizes[i]][x]];v=tuple(a+b for a,b in zip(c,count))
   if max(v)>3:continue
   new=[allowed[j-i]&edges[i,j][x] for j in range(i+1,len(stabs))]
   if all(new):go(chosen+[x],new,v)
 go([], [set(range(len(G[n]))) for n in sizes],(0,)*9)
 return dict(stabs=stabs,sizes=sizes,nodes=nodes,hits=hits,first=first)
for stabs,sizes in [([0,1,3],[2,2,2]),([0,1,3],[2,2,1]),([0,1,3,4],[2,1,1,1])]:print(json.dumps(census(stabs,sizes)))
